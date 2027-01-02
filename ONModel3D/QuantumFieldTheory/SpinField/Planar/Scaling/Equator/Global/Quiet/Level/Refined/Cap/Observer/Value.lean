module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Family

/-! An exterior coefficient is constant through the interval of permissible reciprocal radii. The one-sided limit keeps its definition independent of a chosen enclosing disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial)
open scoped Topology InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t R d K : ℝ} {z x y : H} {X : ℝ → H}
    (h : Heats J l p) (f : Compatible J l p X)
local notation "A₀" => radial J l p
local notation "L₀" => Cone.inverse J l p

def value (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (X : ℝ → H) (z : H) : ℂ :=
  limUnder (𝓝[<] (1:ℝ)) (fun r => ⟪Cone.inverse J l p r z,X r⟫_ℂ)

include h f

theorem constant (hr : r ∈ Ioo (0:ℝ) 1) (hR : R ∈ Ioo (0:ℝ) 1)
    (he : r ≤ R) (hz : z ∈ range (A₀ r)) :
    z ∈ range (A₀ R) ∧ ⟪L₀ r z,X r⟫_ℂ = ⟪L₀ R z,X R⟫_ℂ := by
  have ht := ratio hr hR he
  have hm : R*(r/R) = r := mul_div_cancel₀ _ hR.1.ne'
  have hh := Cone.interval h ⟨hR.1,hR.2.le⟩ ht (v := z) (by rw [hm]; exact hz)
  rw [hm] at hh
  refine ⟨hh.1,?_⟩
  rw [f r hr R hR he,h.radial_symmetric ht,hh.2]

theorem value_eq (hr : r ∈ Ioo (0:ℝ) 1) (hz : z ∈ range (A₀ r)) :
    value J l p X z = ⟪L₀ r z,X r⟫_ℂ := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hr.2).filter_mono (nhdsWithin_le_nhds (s := Iio (1:ℝ)))] with R hR he
  exact (constant h f hr ⟨hr.1.trans he,hR⟩ he.le hz).2

theorem value_read (hr : r ∈ Ioo (0:ℝ) 1) (x : H) :
    value J l p X (A₀ r x) = ⟪x,X r⟫_ℂ := by
  rw [value_eq h f hr (mem_range_self x),Cone.backward h ⟨hr.1,hr.2.le⟩]

theorem value_real (hr : r ∈ Ioo (0:ℝ) 1) (hz : z ∈ range (A₀ r))
    (hx : J.act (X r) = X r) (ha : J.act z = z) :
    conj (value J l p X z) = value J l p X z := by
  rw [value_eq h f hr hz,inner_conj_symm,← J.inner_eq (L₀ r z) (X r),
    Cone.real h ⟨hr.1,hr.2.le⟩ ha hz,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
