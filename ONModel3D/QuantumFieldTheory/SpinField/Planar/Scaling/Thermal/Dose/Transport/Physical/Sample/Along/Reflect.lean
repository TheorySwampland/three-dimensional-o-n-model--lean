module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Matrix
import Mathlib.Tactic.Linarith

/-! Horizontal analyticity across two coordinate mirrors. The bound
only involves the reflected square at each near mirror and the gap
between the mirrors. The translations use an even number of sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

open Filter MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Planar.Recovery.Plane.Cone hiding reflect
open Planar.Recovery.Plane.Sheet.Mirror (half mean reflection reflected_square)
open Planar.Recovery.Plane.Sheet.Mirror.Time (project cross_inner future_project)
open Equator.Loop.Time.Light.Plane (Whole forward)
open Stiffness.Markov (upper lower level mirror reindex)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
open Stress.Fixed.Construction.Transfer (reflect)
open scoped Topology InnerProductSpace ComplexConjugate

local notation "Ω" => SpinConfiguration 2

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {X Y : Ω → ℝ} {A : Set Site}

include hν in
theorem planar (p : Equiv.Perm (Fin 3)) (j : Fin 2) {l u : ℤ} {m : ℕ}
    (hm : (m:ℤ) = u-l) {b : ℝ}
    (hX : IsLocalL2 ν.toMeasure (lower (p 0) l) X)
    (hY : IsLocalL2 ν.toMeasure (upper (p 0) u) Y)
    (hx : reflect (Normal.axis (p 0)) ν.toMeasure (2*l) X X ≤ b)
    (hy : reflect (Normal.axis (p 0)) ν.toMeasure (2*u) Y Y ≤ b) :
    ∃ x y : Whole ν, ‖x‖ * ‖y‖ ≤ b ∧ ∀ k : ℤ,
      (∫ σ, X σ * QFTInfra.LatticeMaximalCorrelation.shift (Pi.single (p j.succ) (2*k)) Y σ ∂ν.toMeasure) =
        (⟪x,move hν j k ((forward hν ^ m) y)⟫_ℂ).re := by
  have h₁ := turn_local hν p l (b := false) hX
  have h₂ := turn_local hν p u (b := true) hY
  refine ⟨plate h₁,plate h₂,?_,?_⟩
  · have hb := plate_norm hν (b := true) h₁
    have hc := plate_norm hν (b := false) h₂
    rw [turn_price hν p l hX.measurable] at hb
    rw [turn_price hν p u hY.measurable] at hc
    nlinarith [sq_nonneg (‖plate h₁‖ - ‖plate h₂‖)]
  intro k
  rw [turn_pair hν p l u hX.measurable hY.measurable j (2*k) hm]
  exact plate_pair hν h₁ h₂ j k m

include hν in
/-- An arbitrary change of the normal and transverse axes. The levels
are actual site coordinates, so the reflection offsets are twice the levels. -/
theorem reflect_line {ι : Type*} {U : Ultrafilter ι} {a : ι → ℝ}
    {k j : Fin 3} {l u : ι → ℤ} {X Y : ι → Ω → ℝ} {d B : ℝ}
    (hkj : k ≠ j) (hd : 0 < d) (hb : 0 ≤ B)
    (ha : Tendsto a (U : Filter ι) (𝓝 0)) (hp : ∀ᶠ i in (U : Filter ι), 0 < a i)
    (hg : Tendsto (fun i => a i * ((u i:ℝ)-l i)) (U : Filter ι) (𝓝 d))
    (hxy : ∀ᶠ i in (U : Filter ι),
      IsLocalL2 ν.toMeasure {z | z k ≤ l i} (X i) ∧
      IsLocalL2 ν.toMeasure {z | u i ≤ z k} (Y i) ∧
      reflect (Normal.axis k) ν.toMeasure (2*l i) (X i) (X i) ≤ B ∧
      reflect (Normal.axis k) ν.toMeasure (2*u i) (Y i) (Y i) ≤ B) :
    ∃ g : ℝ → ℝ, (∀ t, AnalyticAt ℝ g t) ∧
      (∀ n t, |iteratedDeriv n g t| ≤ B*(1000000/d)^n*n.factorial) ∧
      ∀ (r : ι → ℤ) t, Tendsto (fun i => 2*a i * r i) (U : Filter ι) (𝓝 t) →
        Tendsto (fun i => ∫ σ, X i σ * QFTInfra.LatticeMaximalCorrelation.shift
          (Pi.single j (2*r i)) (Y i) σ ∂ν.toMeasure) (U : Filter ι) (𝓝 (g t)) := by
  let p := Equiv.swap (0 : Fin 3) k
  have h₀ : p 0 = k := Equiv.swap_apply_left ..
  have hj : p.symm j ≠ 0 := by
    intro he
    exact hkj ((h₀.symm.trans (congrArg p he.symm)).trans (p.apply_symm_apply j))
  let e := (p.symm j).pred hj
  have he : p e.succ = j := by rw [show e.succ = p.symm j from Fin.succ_pred ..,p.apply_symm_apply]
  let m (i : ι) := (u i-l i).toNat
  have hl : ∀ᶠ i in (U : Filter ι),
      (m i:ℤ) = u i-l i ∧ d ≤ 2*a i*(m i:ℝ) := by
    filter_upwards [hg.eventually (Ioi_mem_nhds (show d/2 < d by linarith)),hp] with i hi hi'
    have hz : 0 < (u i:ℝ)-l i := pos_of_mul_pos_right
      ((half_pos hd).trans hi) hi'.le
    have hm : (m i:ℤ) = u i-l i := Int.toNat_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast (sub_pos.mp hz).le))
    refine ⟨hm,?_⟩
    have hcast := congrArg (Int.cast (R := ℝ)) hm
    push_cast at hcast
    rw [hcast]
    linarith
  have ht := ha.const_mul 2
  rw [mul_zero] at ht
  refine representation_line hν e hd hb ht (hp.mono fun _ hi => mul_pos two_pos hi)
    (m := m) (hl.mono fun _ hi => hi.2)
    (q := fun i n => ∫ σ, X i σ * QFTInfra.LatticeMaximalCorrelation.shift
      (Pi.single j (2*n)) (Y i) σ ∂ν.toMeasure) ?_
  filter_upwards [hl,hxy] with i hi h
  rw [← h₀] at h
  rw [← he]
  exact planar hν p e hi.1 h.1 h.2.1 h.2.2.1 h.2.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
