module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Higher

/-! Only the even point kernels of order at least four have to
be compared at small dilations of an exact-power orbit. No hypothesis
at coincident points or on smeared magnetic laws is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {η c C Δ : ℝ}
    {a z a' z' : ℕ → Spacing} {b : ℕ → Band}
    {q : FieldLaw 2 → ℝ → ℝ} {Z : FieldLaw 2 → ℝ}

def Higher (P : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∃ t : ℕ → Spacing, Vanishing t ∧ ∀ i,
    let r := Real.exp (t i).val
    ∀ n : ℕ, 4 ≤ n → Even n → ∀ (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      Equator.Magnetic.kernel P n l (r • x) =
        r ^ (-(n:ℝ) * Δ) * Equator.Magnetic.kernel P n l x

theorem Higher.of_all (h : Equator.Rigid.Higher P Δ) : Higher P Δ := by
  let t (i : ℕ) := reciprocal (i+1) (Nat.succ_pos i)
  have ht : Vanishing t := vanishing_reciprocal (fun _ _ hi => Nat.succ_lt_succ hi) (fun _ => Nat.succ_pos _)
  exact ⟨t,ht,fun i n hn he l x hx => h n hn he l x hx ⟨_,Real.exp_pos (t i).val⟩⟩

theorem EvenTests.matching (a₀ : EvenTests P Q)
    (h : Realization S b a z P) (h' : Realization S b a' z' Q) : Match S b a z a' z' := by
  intro n hn he l f hf
  let F := fun i => componentTest (N := 2) (l i) (f i)
  have hv : mixedMoment P F - mixedMoment Q F = 0 := sub_eq_zero.mpr (a₀ n hn he l f hf)
  have ht := ((h.field.2 n F).2.2).sub (h'.field.2 n F).2.2
  rw [hv] at ht
  exact ht

theorem Higher.balance (hh : Higher P Δ) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), profile P r = r ^ (-2*Δ)) : Balance S P Δ := by
  obtain ⟨t,ht,h⟩ := hh
  refine ⟨t,ht,fun i => ?_⟩
  obtain ⟨b,a,z,h₁⟩ := hP
  have hP : P ∈ family S := ⟨b,a,z,h₁⟩
  have h₂ := rescale h₁ hS hg hη hc hp (t i).val
  have hQ := hg.action_mem hη hc hC hS hP (t i).val
  have hu : Integral.Same P (action (t i).val P) := by
    intro n hn he l x hx
    by_cases hk : 4 ≤ n
    · exact fixed_entry h₁ hS (Real.exp_pos _) h₂ l hx (h i n hk he l x hx)
    have htwo : n = 2 := by obtain ⟨_,_⟩ := he; omega
    subst n
    exact pair_eq hS hP hQ (profile_action hS hg hη hc hP hp _) l x hx
  exact ⟨b,a,z,h₁,(hu.evenTests hS hg hη hc hC hP hQ).matching h₁ h₂⟩

theorem Higher.scales (hh : Higher P Δ) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), profile P r = r ^ (-2*Δ)) : Scales P Δ :=
  (hh.balance hS hg hη hc hC hP hp).scales hS hg hη hc hC hP hp

def Kernels (S : LatticeFamily) (q : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ) : Prop :=
  ∀ P ∈ family S, Quiet q Z P → ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 →
    (∀ t > (0:ℝ), profile P t = t ^ (-2*Δ)) → Higher P Δ

theorem Kernels.powers (a : Kernels S q Z) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) : Powers S q Z :=
  fun P hP hh Δ hl hu hp => (a P hP hh Δ hl hu hp).balance hS hg hη hc hC hP hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
