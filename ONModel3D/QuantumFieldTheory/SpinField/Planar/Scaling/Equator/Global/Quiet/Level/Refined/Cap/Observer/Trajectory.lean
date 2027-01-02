module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Radius
import Mathlib.Tactic.Linarith

/-! For bounded modular time, use a common radius of inversion. Compatibility then gives one continuous trajectory, including for non-real insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial unitRadial)
open scoped Topology InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t R d K : ℝ} {z x y : H} {X : ℝ → H}
    (h : Heats J l p) (f : Compatible J l p X)
local notation "A₀" => radial J l p
local notation "L₀" => Cone.inverse J l p
variable [CompleteSpace H] {E : StandardSubspace H}
local notation "U₀" => unitary E


def trajectory (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (E : StandardSubspace H) (X : ℝ → H) (z : H) (t : ℝ) : ℂ :=
  value J l p X (unitary E (-t) z)

structure Admissible (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (E : StandardSubspace H) (z : H) : Prop where
  inside : ∀ {K r t : ℝ}, 0 ≤ K → r ∈ Ioc (0:ℝ) 1 → (r*r)⁻¹ ≤ 1+Boost.Collar.gap K →
    |t| ≤ K+2 → unitary E (-t) z ∈ range (radial J l p r)
  continuous : ∀ {K r : ℝ}, 0 ≤ K → r ∈ Ioc (0:ℝ) 1 →
    ((r*r)*(r*r))⁻¹ ≤ 1+Boost.Collar.gap K →
    ContinuousOn (fun t => Cone.inverse J l p r (unitary E (-t) z)) (Icc (-(K+2)) (K+2))

theorem Admissible.near_one (hz : Admissible J l p E z) (t : ℝ) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 ∧ U₀ (-t) z ∈ range (A₀ r) := by
  filter_upwards [close_to_one |t|] with r hr
  have hm : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1.1,hr.1.2.le⟩
  exact ⟨hr.1,hz.inside (abs_nonneg t) hm
    (Cone.Probe.smaller (Cone.Probe.product hm) hr.2) (by linarith only)⟩

include h f in
theorem Admissible.curve (hz : Admissible J l p E z) :
    Continuous (trajectory J l p E X z) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨r,hr,hi⟩ := (close_to_one |t|).exists
  have hm : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
  have hs := Cone.Probe.smaller (Cone.Probe.product hm) hi
  have ho : Icc (-(|t|+2)) (|t|+2) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith only [neg_abs_le t]) (by linarith only [le_abs_self t])
  have he := (hz.continuous (abs_nonneg t) hm hi).continuousAt ho
  refine (he.inner (𝕜 := ℂ) (continuousAt_const (y := X r))).congr ?_
  filter_upwards [ho] with u hu
  exact (value_eq h f hr (hz.inside (abs_nonneg t) hm hs (abs_le.mpr hu))).symm

include h in
theorem Admissible.add (hx : Admissible J l p E x) (hy : Admissible J l p E y)
    (a : ℂ) : Admissible J l p E (x + a • y) := by
  have he {K r : ℝ} (hk : 0 ≤ K) (hr : r ∈ Ioc (0:ℝ) 1)
      (hi : (r*r)⁻¹ ≤ 1+Boost.Collar.gap K) {t} (ht : |t| ≤ K+2) :
      A₀ r (L₀ r (U₀ (-t) x) + a • L₀ r (U₀ (-t) y)) = U₀ (-t) (x+a • y) := by
    rw [map_add,map_smul,Cone.forward (hx.inside hk hr hi ht),Cone.forward (hy.inside hk hr hi ht),
      map_add,map_smul]
  refine ⟨fun hk hr hi ht => ⟨_,he hk hr hi ht⟩,fun hk hr hi => ?_⟩
  refine ((hx.continuous hk hr hi).add ((continuousOn_const (c := a)).smul (hy.continuous hk hr hi))).congr ?_
  intro t ht
  apply Cone.inj h hr
  have hh := he hk hr (Cone.Probe.smaller (Cone.Probe.product hr) hi) (abs_le.mpr ht)
  exact (Cone.forward ⟨_,hh⟩).trans hh.symm

include h f in
theorem Admissible.linear (hx : Admissible J l p E x) (hy : Admissible J l p E y)
    (a : ℂ) (t : ℝ) : trajectory J l p E X (x+a • y) t =
      trajectory J l p E X x t + conj a * trajectory J l p E X y t := by
  obtain ⟨r,⟨hr,u,hu⟩,_,v,hv⟩ := ((hx.near_one t).and (hy.near_one t)).exists
  unfold trajectory
  rw [map_add,map_smul,← hu,← hv,← map_smul,← map_add,value_read h f hr,
    value_read h f hr,value_read h f hr,inner_add_left,inner_smul_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
