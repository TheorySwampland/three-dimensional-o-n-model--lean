module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Expansion.Word

/-! Free-volume form of Probe.Pair.expand. The signed dipole combination
and the coefficient of the bare square are kept until the two direct
pairings can be cancelled. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Probe (single continuous_single)

variable (ν : State) (v : Dose) (P N : Legs) (G : ℝ) (i j : Site)

theorem insert_physicalPair_words :
    let D := fun c d : Bool => insert ν v P N (fun s => word (spin s) [(c,i)] [(d,j)])
    insert ν v P N (Response.physicalPair G i j) =
      insert ν v P N (fun s => single i s * single j s) +
        insert ν v P N (fun s => word (spin s) [(true,i),(false,i)] [(true,j),(false,j)]) / 2 -
        2 * G * ((D true true + D false false - D true false - D false true) / 2) +
        G ^ 2 * physical ν v P N := by
  let D (c d : Bool) (s : Sample Site) := word (spin s) [(c,i)] [(d,j)]
  let A (s : Sample Site) := single i s * single j s
  let B (s : Sample Site) := word (spin s) [(true,i),(false,i)] [(true,j),(false,j)]
  let T (s : Sample Site) := D true true s + D false false s - D true false s - D false true s
  have hD (c d : Bool) : Continuous (D c d) := continuous_word continuous_spin _ _
  have hA : Continuous A := (continuous_single i).mul (continuous_single j)
  have hB : Continuous (fun s => B s / 2) := (continuous_word continuous_spin _ _).div_const _
  have h₁ : Continuous (fun s => D true true s + D false false s) := (hD _ _).add (hD _ _)
  have h₂ : Continuous (fun s => D true true s + D false false s - D true false s) :=
    h₁.sub (hD _ _)
  have hT : Continuous T := h₂.sub (hD _ _)
  have h₃ : Continuous (fun s => A s + B s / 2) := hA.add hB
  have h₄ : Continuous (fun s => 2 * G * (T s / 2)) := continuous_const.mul (hT.div_const _)
  have h₅ : Continuous (fun s => A s + B s / 2 - 2 * G * (T s / 2)) := h₃.sub h₄
  change insert ν v P N (fun s => A s + B s / 2 - 2 * G * (T s / 2) + G ^ 2) = _
  rw [insert_add ν v P N h₅ continuous_const,insert_const,insert_one,insert_sub ν v P N h₃ h₄,
    insert_add ν v P N hA hB,insert_div,insert_const_mul,insert_div]
  unfold T
  rw [insert_sub ν v P N h₂ (hD false true),insert_sub ν v P N h₁ (hD true false),
    insert_add ν v P N (hD true true) (hD false false)]

/-- Each real word contributes its two orientations with weight one half.
The four terms of D retain the original signs of their layers. -/
theorem insert_physicalPair :
    let D := fun c d : Bool => (physical ν v ((c,i)::P) ((d,j)::N) +
      physical ν v ((d,j)::P) ((c,i)::N)) / 2
    insert ν v P N (Response.physicalPair G i j) =
      (∑ c : Bool, ∑ d : Bool,
        physical ν v ((c,i)::(d,j)::P) ((!c,i)::(!d,j)::N)) / 4 +
      (physical ν v ((true,i)::(false,i)::P) ((true,j)::(false,j)::N) +
        physical ν v ((true,j)::(false,j)::P) ((true,i)::(false,i)::N)) / 2 / 2 -
      2 * G * ((D true true + D false false - D true false - D false true) / 2) +
      G ^ 2 * physical ν v P N := by
  simpa only [insert_word,insert_pair,List.cons_append,List.nil_append] using
    insert_physicalPair_words ν v P N G i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
