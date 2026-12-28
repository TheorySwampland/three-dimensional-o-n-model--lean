module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Identify

/-! # Wiring a separating set before estimating the two harmonics -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open StatisticalMechanics PhaseDiagram XY NonGaussian.Bridge
open Scaling.Thermal.Ring Scaling.Thermal.Ring.Patch

variable {V I E : Type}

/-- Merging vertices only increases the real two-point function. -/
theorem moment_identify [Fintype V] [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph V E)
    (π : V → I) (a b : V) :
    moment g a b ≤ moment (identify g π) (π a) (π b) := by
  have h := Lattice.Certificate.fourier_identify g π a b 1
  rw [pow_one,pow_one] at h
  exact h

variable [DecidableEq V] {A B L R F : Finset V}

private def leftSide (L : Finset V) : Finset (Option (Option V)) :=
  insert none (L.image (fun x => some (some x)))

private def rightSide (R : Finset V) : Finset (Option (Option V)) :=
  insert (some none) (R.image (fun x => some (some x)))

private theorem side_disjoint (hd : Disjoint L R) : Disjoint (leftSide L) (rightSide R) := by
  refine Finset.disjoint_left.mpr ?_
  rintro (_ | (_ | x)) h₁ h₂
  · simp [rightSide] at h₂
  · simp [leftSide] at h₁
  · simp [leftSide,rightSide] at h₁ h₂
    exact Finset.disjoint_left.mp hd h₁ h₂

private def gather (F : Finset V) : Option (Option V) → Option (Option (Option V))
  | none => some none
  | some none => some (some none)
  | some (some i) => if i ∈ F then none else some (some (some i))

private theorem gather_left (hd : Disjoint (L∪F) B) {x : V} (hx : x ∈ L∪F) :
    OnSide (leftSide L) (gather F (root A B x)) := by
  have hb := Finset.disjoint_left.mp hd hx
  by_cases ha : x ∈ A
  · simp [OnSide,leftSide,gather,root,ha]
  by_cases hf : x ∈ F
  · simp [OnSide,gather,root,ha,hb,hf]
  have hl := (Finset.mem_union.mp hx).resolve_right hf
  simp [OnSide,leftSide,gather,root,ha,hb,hf,hl]

private theorem gather_right (hd : Disjoint (R∪F) A) {x : V} (hx : x ∈ R∪F) :
    OnSide (rightSide R) (gather F (root A B x)) := by
  have ha := Finset.disjoint_left.mp hd hx
  by_cases hb : x ∈ B
  · simp [OnSide,rightSide,gather,root,ha,hb]
  by_cases hf : x ∈ F
  · simp [OnSide,gather,root,ha,hb,hf]
  have hr := (Finset.mem_union.mp hx).resolve_right hf
  simp [OnSide,rightSide,gather,root,ha,hb,hf,hr]

private theorem merge_left (hd : Disjoint (L∪F) B) :
    (fun x : V => (gather F (root A B x)).elim none id) = root (A∪F) B := by
  funext x
  by_cases ha : x ∈ A
  · simp [root,gather,ha]
  by_cases hb : x ∈ B
  · have hf : x ∉ F := fun h => Finset.disjoint_left.mp hd (Finset.mem_union_right _ h) hb
    simp [root,gather,ha,hb,hf]
  by_cases hf : x ∈ F <;> simp [root,gather,ha,hb,hf]

private theorem merge_right (A B F : Finset V) :
    (fun x : V => (gather F (root A B x)).elim (some none) id) = root A (B∪F) := by
  funext x
  by_cases ha : x ∈ A
  · simp [root,gather,ha]
  by_cases hb : x ∈ B
  · simp [root,gather,ha,hb]
  by_cases hf : x ∈ F <;> simp [root,gather,ha,hb,hf]

/-- Short the separator to a new free angle. The two sides now meet
at one vertex, so their harmonic factors. Contracting this vertex into
one of the two endpoints increases the corresponding factor. -/
theorem series [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)
    (hd : Disjoint L R) (ha : Disjoint (R∪F) A) (hb : Disjoint (L∪F) B)
    (hcut : ∀ e, (g.left e ∈ L∪F ∧ g.right e ∈ L∪F) ∨
      (g.left e ∈ R∪F ∧ g.right e ∈ R∪F)) :
    τ g A B ≤ τ g A (B∪F) * τ g (A∪F) B := by
  let G := identify (identify g (root A B)) (gather F)
  let i : Option (Option V) := none
  let j : Option (Option V) := some none
  have hu : τ g A B ≤ moment G (some i) (some j) :=
    moment_identify (identify g (root A B)) (gather F) i j
  have he (e : E) : Within G (leftSide L) e ∨ Within G (rightSide R) e := by
    rcases hcut e with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact .inl ⟨gather_left hb hl,gather_left hb hr⟩
    · exact .inr ⟨gather_right ha hl,gather_right ha hr⟩
  rw [cut_moment G (side_disjoint hd) he
    (show i ∈ leftSide L from Finset.mem_insert_self _ _)
    (show j ∈ rightSide R from Finset.mem_insert_self _ _)] at hu

  refine hu.trans (mul_le_mul ?_ ?_ (moment_nonneg _ _ _) (Patch.nonneg _ _ _))
  · let π (x : Option (Option (Option V))) := x.elim (some none) id
    have heq : identify G π = identify g (root A (B∪F)) :=
      congrArg (identify g) (merge_right A B F)
    have hm := moment_identify G π (some i) none
    rw [heq] at hm
    exact hm
  · let π (x : Option (Option (Option V))) := x.elim none id
    have heq : identify G π = identify g (root (A∪F) B) :=
      congrArg (identify g) (merge_left hb)
    have hm := moment_identify G π none (some j)
    rw [heq] at hm
    exact hm

private theorem swap_le [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)
    (hd : Disjoint A B) : τ g A B ≤ τ g B A := by
  let π := Equiv.swap (none : Option (Option V)) (some none)
  have he : π ∘ root A B = root B A := by
    funext x
    by_cases ha : x ∈ A
    · have hb := Finset.disjoint_left.mp hd ha
      simp [π,root,ha,hb]
    by_cases hb : x ∈ B
    · simp [π,root,ha,hb]
    · simp [π,root,ha,hb,Equiv.swap_apply_def]
  have hm := moment_identify (identify g (root A B)) π none (some none)
  have heq : identify (identify g (root A B)) π = identify g (root B A) :=
    congrArg (identify g) he
  rw [heq,moment_comm _ (π none)] at hm
  simp only [π,Equiv.swap_apply_left,Equiv.swap_apply_right] at hm
  exact hm

theorem wire_comm {S T : Finset Site} (Ω : Finset Site) (hd : Disjoint S T) :
    wire Ω S T = wire Ω T S :=
  le_antisymm (swap_le _ (region_disjoint hd)) (swap_le _ (region_disjoint hd.symm))
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
