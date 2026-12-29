module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Reflection.Retreat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Axis

/-! The two rays of lattice correlations share a vertical clearance.
Moving along either ray preserves the clearance of the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState translate)
open Stress.Fixed.Gap.Report (Test)

local notation "Ω" => SpinConfiguration 2

def correlation (ν : ProbabilityMeasure Ω) (F : Ω → ℝ) (i : Fin 2) (L m p q : ℕ) : ℝ :=
  ∫ σ, F σ * F (translate (Pi.single 0 ((4*m*L:ℕ):ℤ) +
    ((2*p:ℕ):ℤ) • step i 1 + ((2*q:ℕ):ℤ) • step i (-1)) σ) ∂ν.toMeasure

private theorem eventually_abs_height {A : Set Site} (hA : A.Finite) (i : Fin 2) (s : ℤ) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ A, |height i s x| ≤ (m:ℤ) := by
  classical
  have he : ∀ᶠ m : ℕ in atTop, ∀ x ∈ hA.toFinset, |height i s x| ≤ (m:ℤ) :=
    (eventually_all_finset _).mpr (fun x _ => (eventually_ge_atTop |height i s x|.toNat).mono
      fun m hm => by
        have hcast : ((|height i s x|.toNat : ℕ) : ℤ) ≤ (m:ℤ) := by exact_mod_cast hm
        rwa [Int.toNat_of_nonneg (abs_nonneg _)] at hcast)
  exact he.mono (fun _ hm x hx => hm x (hA.mem_toFinset.mpr hx))

private def along (ν : ProbabilityMeasure Ω) (F : Ω → ℝ) (i : Fin 2) (s : ℤ)
    (L m j k : ℕ) : ℝ :=
  ∫ σ, F σ * F (translate (Pi.single 0 ((4*m*L:ℕ):ℤ) +
    ((2*j:ℕ):ℤ) • step i (-s) + ((2*k:ℕ):ℤ) • step i s) σ) ∂ν.toMeasure

private theorem along_difference {ν : ProbabilityMeasure Ω}
    (hr : IsReflectionPositiveState ν.toMeasure) {A : Set Site} (hA : A.Finite)
    {F : Ω → ℝ} {K : ℝ} (hF : Test F K) (hd : DependsOn F A) (i : Fin 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (L : ℕ) (hL : 0 < L) (m j h k : ℕ)
    (hm : ∀ x ∈ A, |height i s x| ≤ (m:ℤ)) :
    |(delta h^(4*m)) (along ν F i s (8*L) m j) k| ≤
      (2*K^2) * ((h:ℝ)/(L+1))^(4*m) := by
  let v : Site := Pi.single 0 ((4*m*(8*L):ℕ):ℤ)
  let w := v + ((2*j:ℕ):ℤ) • step i (-s)
  have hleft : ∀ x ∈ A, height i s x ≤ (m:ℤ) := fun x hx => (abs_le.mp (hm x hx)).2
  have hright : ∀ x ∈ A, (m:ℤ)+4*((4*m:ℕ):ℤ)*L ≤ height i s (w+x) := by
    intro x hx
    have ht : height i s v = ((4*m*(8*L):ℕ):ℤ) := by
      simp [height,v,Fin.succ_ne_zero i]
    rw [height_add,show height i s w = height i s v from height_other i hs _ _,ht]
    have hlo := (abs_le.mp (hm x hx)).1
    have hprod : (m:ℤ) ≤ (m:ℤ)*L :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) (by exact_mod_cast hL)
    push_cast
    linarith only [hlo,hprod]
  have hb := cross_difference_at hr i hs (m:ℤ) w L h (4*m) k hA hA hleft hright hF hF hd hd
  delta along
  simpa only [w,v,show (K+K)^2/2 = 2*K^2 by ring] using hb

/-- One bound applies to the real correlation and both families of
single-coordinate differences, uniformly in the unused coordinate. -/
theorem correlation_bounds {ν : ProbabilityMeasure Ω}
    (hr : IsReflectionPositiveState ν.toMeasure) {A : Set Site} (hA : A.Finite)
    {F : Ω → ℝ} {K : ℝ} (hF : Test F K) (hd : DependsOn F A) (i : Fin 2)
    (L : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      let f := correlation ν F i (8*L) m
      (∀ p q, |f p q| ≤ C) ∧
      (∀ h p q, |(Mixed.dx h^(4*m)) f p q| ≤ C * ((h:ℝ)/(L+1))^(4*m)) ∧
      ∀ h p q, |(Mixed.dy h^(4*m)) f p q| ≤ C * ((h:ℝ)/(L+1))^(4*m) := by
  refine ⟨2*K^2, by positivity, ?_⟩
  filter_upwards [eventually_abs_height hA i 1,eventually_abs_height hA i (-1)] with m hp hq
  intro f
  refine ⟨?_,?_,?_⟩
  · intro p q
    let a : Site := Pi.single 0 ((4*m*(8*L):ℕ):ℤ) +
      ((2*p:ℕ):ℤ) • step i 1 + ((2*q:ℕ):ℤ) • step i (-1)
    have hFa : Test (F ∘ translate a) K :=
      ⟨hF.1.comp (hr.stationary a).measurable,fun σ => hF.2 (translate a σ)⟩
    exact ((hF.mul hFa).mean ν.toMeasure).trans (by nlinarith [sq_nonneg K])
  · intro h p q
    rw [Mixed.dx_power]
    have he : (fun j => f j q) = along ν F i 1 (8*L) m q := by
      funext j
      simp only [f,correlation,along]
      rw [add_right_comm]
    rw [he]
    exact along_difference hr hA hF hd i (.inl rfl) L hL m q h p hp
  · intro h p q
    rw [Mixed.dy_power]
    have he : f p = along ν F i (-1) (8*L) m p := by
      funext j
      simp only [f,correlation,along,neg_neg]
    rw [he]
    exact along_difference hr hA hF hd i (.inr rfl) L hL m p h q hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
