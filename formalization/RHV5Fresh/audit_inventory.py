#!/usr/bin/env python3
"""
RHV5Fresh inventory audit: count definitions, lemmas, theorems, lines.
"""

import os
import re
import json

rhv5_path = os.path.join(os.path.dirname(__file__), "RHV5Fresh")

# Counters
file_count = 0
total_lines = 0
total_chars = 0
definitions = []
structures = []
objects = []
lemmas = []
theorems = []
sorry_lines = []
admit_lines = []

# Patterns
def_pattern = re.compile(r'^\s*def\s+(\w+)', re.MULTILINE)
structure_pattern = re.compile(r'^\s*structure\s+(\w+)', re.MULTILINE)
object_pattern = re.compile(r'^\s*object\s+(\w+)', re.MULTILINE)
lemma_pattern = re.compile(r'^\s*lemma\s+(\w+)', re.MULTILINE)
theorem_pattern = re.compile(r'^\s*theorem\s+(\w+)', re.MULTILINE)
axiom_pattern = re.compile(r'^\s*axiom\s+(\w+)', re.MULTILINE)
sorry_pattern = re.compile(r'\bsorry\b')
admit_pattern = re.compile(r'\badmit\b')

for root, dirs, files in os.walk(rhv5_path):
    for fname in sorted(files):
        if fname.endswith(".lean"):
            fpath = os.path.join(root, fname)
            with open(fpath) as f:
                content = f.read()

            file_count += 1
            lines = content.split("\n")
            total_lines += len(lines)
            total_chars += len(content)

            # Parse content
            for match in def_pattern.finditer(content):
                definitions.append((match.group(1), fname))

            for match in structure_pattern.finditer(content):
                structures.append((match.group(1), fname))

            for match in object_pattern.finditer(content):
                objects.append((match.group(1), fname))

            for match in lemma_pattern.finditer(content):
                lemmas.append((match.group(1), fname))

            for match in theorem_pattern.finditer(content):
                theorems.append((match.group(1), fname))

            # Count sorry/admit
            sorry_count = len(sorry_pattern.findall(content))
            admit_count = len(admit_pattern.findall(content))

            if sorry_count > 0:
                sorry_lines.append((fname, sorry_count))
            if admit_count > 0:
                admit_lines.append((fname, admit_count))

# Output inventory
inventory = {
    "lean_file_count": file_count,
    "total_lean_lines": total_lines,
    "total_lean_characters": total_chars,
    "definition_count": len(definitions),
    "structure_count": len(structures),
    "object_count": len(objects),
    "lemma_count": len(lemmas),
    "theorem_count": len(theorems),
    "sorry_count": sum(count for _, count in sorry_lines),
    "admit_count": sum(count for _, count in admit_lines),
    "files_with_sorry": sorry_lines,
    "files_with_admit": admit_lines,
    "definitions": definitions,
    "structures": structures,
    "objects": objects,
    "lemmas": lemmas,
    "theorems": theorems,
}

# Save as JSON
output_file = os.path.join(os.path.dirname(__file__), "inventory.json")
with open(output_file, "w") as f:
    json.dump(inventory, f, indent=2)

# Print summary
print("=== RHV5Fresh Inventory ===")
print(f"Lean files: {file_count}")
print(f"Total lines: {total_lines}")
print(f"Total characters: {total_chars}")
print()
print(f"Definitions: {len(definitions)}")
print(f"Structures: {len(structures)}")
print(f"Objects: {len(objects)}")
print(f"Lemmas: {len(lemmas)}")
print(f"Theorems: {len(theorems)}")
print()
print(f"Sorry count: {sum(count for _, count in sorry_lines)}")
print(f"Admit count: {sum(count for _, count in admit_lines)}")
print()
print(f"Inventory saved to: {output_file}")

if sorry_lines:
    print("\n⚠️  Files with sorry:")
    for fname, count in sorry_lines:
        print(f"  {fname}: {count}")

if admit_lines:
    print("\n⚠️  Files with admit:")
    for fname, count in admit_lines:
        print(f"  {fname}: {count}")

if not sorry_lines and not admit_lines:
    print("\n✓ Zero sorry, zero admit")
