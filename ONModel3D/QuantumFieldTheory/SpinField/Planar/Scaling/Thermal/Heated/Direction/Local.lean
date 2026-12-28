module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Reading

/-! The heat budget only uses the annular pairs of the actual
tables. A separate real derivative test at each fixed order suffices.
The permitted power of the radius is common to all orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction

open Critical Heat Filter NonGaussian MeasureTheory Set
open Reheat (profile)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e M : ℝ} {N : ℕ}

def observations (he : Insertion h E) (N : ℕ) (s : ℝ) : Set (Sensor.Observation h) :=
  {y | ∃ (hs : Far N s) (x : Table N s) (z : Point 2) (hz : ‖z‖ ≤ N+3),
    y = x.sensor he hs z hz}

theorem Tests.probe (a : Tests E N M) (he : Insertion h E) (hg : Relative (profile P))
    (j : ℕ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ s : ℝ in atTop, ∀ y ∈ observations he N s,
      Probe j (D * s ^ (M+2))
        (localProbe volume (Ball.weight y.z (c*s)) (Sensor.density h y.pair 0)) := by
  obtain ⟨c,D,hc,hc',hD,hf⟩ := a (j+3)
  obtain ⟨k,hk,hk'⟩ := hg.denominator (show 0 < (N:ℝ)+1 by positivity)
  refine ⟨c,(1+↑(j+2:ℕ)) * D / k,hc,by positivity,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with s hs hs' y hy
  obtain ⟨h₁,x,z,hz,rfl⟩ := hy
  have hpos := h₁.positive
  have hd := h₁.separated x hz
  have hr := Collision.radius_pos (sub_ne_zero.mpr hd.1)
  have hh := hk' s _ hs' (div_pos hr hpos) ((div_le_iff₀ hpos).mpr hd.2.1)
  rw [mul_div_cancel₀ _ hpos.ne'] at hh
  have ho := fun u hu v hv => separated h₁ hc hc' x hz (x := u) hu (v := v) hv
  have hB := (hs x z hz).bounds he hg hd.1 ho
  have hb := hB.probe (ρ := Sensor.density h (x.left,x.right) 0)
    (hg.positive _ hr) (mul_pos hc hpos) (z := z) (fun u hu v hv => by
      rw [he.density_eq hd.1 (ho u (inside hu) v hv),ray,iteratedDeriv_zero])
  refine ⟨hb.smooth,fun b hb' => (hb.bound b hb').trans ?_⟩
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hh).trans_eq ?_
  rw [Real.rpow_add hpos,Real.rpow_neg hpos.le]
  field_simp

theorem Tests.localWindow (a : Tests E N M) (he : Insertion h E)
    (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) :
    DipoleData.Local (fun s => (fun x : Sensor.Observation h =>
      x.data hf hν hS hp (hr.tendsto_T hν hp) hr hd ht hz) '' observations he N s) (M+2) := by
  intro j
  obtain ⟨c,D,hc,hD,hh⟩ := a.probe he hg j
  let K := max D (max (c^3 * Ball.mass)⁻¹ (3*t*(3-e))⁻¹)
  have hl : D ≤ K := le_max_left _ _
  refine ⟨K,hD.trans_le hl,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with s hs hs' d hd'
  obtain ⟨x,hx,rfl⟩ := hd'
  have hw := Ball.window x.z hc hs'
  have hy := hs x hx
  refine ⟨_,⟨hw.integral,hw.unit,hw.nonneg,?_,hw.shrink⟩,
    (le_max_right _ _).trans (le_max_right _ _),hy.smooth,fun b hb =>
      (hy.bound b hb).trans (mul_le_mul_of_nonneg_right hl (by positivity))⟩
  intro b hb
  exact (hw.height b hb).mono fun _ hm =>
    hm.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction
