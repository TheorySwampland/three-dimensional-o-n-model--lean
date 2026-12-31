module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Primary.Unit

/-! Along the selected tangent, the projected and primary readings agree on the axial pole. The marked error vanishes after division by the same bond unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open Insertion (centered centered_continuous)

namespace Derivative

private theorem ratio_price {M G P Q t a b L u c B : ℝ}
    (hM : 0 < M) (hG : 0 < G) (hP : 0 < P) (hQ : 0 < Q)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B)
    (hp : P ≤ Q) (hg : c ≤ G) (hs : t ≤ a) (he : u*b ≤ B)
    (hid : G*a*L^2 = M*b) :
    u*(M⁻¹*(8*(t^2*P*C*L^2)))/Q ≤ 8*C*B/c*t := by
  calc
    _ = (8*C*(u*b)/G*t)*(t/a)*(P/Q) := by
      field_simp
      nlinarith only [hid]
    _ ≤ 8*C*(u*b)/G*t :=
      (mul_le_of_le_one_right (by positivity) ((div_le_one hQ).mpr hp)).trans
        (mul_le_of_le_one_right (by positivity) ((div_le_one ha).mpr hs))
    _ ≤ _ := by gcongr

namespace Run

variable {d : Fin 3} {H η c D : ℝ} (w : Run s d K C H η c D)
    {Q : FieldLaw 2} {m : Horizon.Scale ν S hS p Q} {Δ : ℝ} {σ : Crossing.Spectrum}

theorem match_pole (b : Insertion.Base ν S hS p) (hs : s.Bounds) (r : Bond.Radial Q Δ σ) :
    ∀ᶠ i in atTop, w.read i (Axial.poleTest m r w.site i) = w.aux i (Axial.poleTest m r w.site i) := by
  filter_upwards [w.fits 65,w.growth.reader 1 le_rfl,(w.primary_growth b hs).reader 1 le_rfl]
    with i hi hl hf
  have he : Axial.poleTest m r w.site i = m.unit r i • probe (w.site i) := rfl
  rw [he,hl.smul _ _ (probe_continuous _),hf.smul _ _ (probe_continuous _)]
  have hh := (w.pick i).agree hi
  rw [Pi.sub_apply,sub_eq_zero] at hh
  simp only [read,aux,site,Record.normalized,Record.adjusted,Pi.smul_apply,hh]

theorem match_mark (b : Insertion.Base ν S hS p) (hs : s.Bounds) (r : Bond.Radial Q Δ σ)
    (hu : ∀ i, m.u i = 64*w.width i) (hβ : m.β = s.β ∘ w.index)
    (hμ : m.law = s.law ∘ w.index) :
    Tendsto (Axial.marked m r w.site (w.read-w.aux)) atTop (𝓝 0) := by
  have hm : Tendsto (fun i => (w.width i:ℝ) * Thermal.m (m.β i)) atTop (𝓝 0) := by
    rw [hβ]
    exact w.mass hs
  obtain ⟨B,hB,hb⟩ := Axial.unit_level r hu hm
  have ht := w.limit.const_mul (8*C*B/c)
  rw [mul_zero] at ht
  have hN : ∀ᶠ i in atTop, m.u i ≤ s.n (w.index i) := by
    have hh := w.relative.const_mul 64
    rw [mul_zero] at hh
    filter_upwards [hh.eventually_le_const zero_lt_one] with i hi
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (s.pos _)),one_mul] at hi
    rw [hu]
    exact_mod_cast hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [w.fits 65,w.growth.reader 1 le_rfl,(w.primary_growth b hs).reader 1 le_rfl,
    hN,hb,ht.eventually_lt_const hε] with i hi hl hf hn h₁ h₂
  let a := w.pick i
  let X := probe a.pole * centered (s.law a.i) 0
  have hX : Continuous X := (probe_continuous _).mul (centered_continuous _ _)
  have he : Axial.poleTest m r w.site i * centered (m.law i) 0 = m.unit r i • X := by
    rw [hμ]
    exact funext fun τ => mul_assoc _ _ _
  have hv : (w.read i-w.aux i) X = a.cost⁻¹ * (a.plain-a.correction) X := by
    change a.cost⁻¹ * a.plain X - a.cost⁻¹ * a.correction X = _
    rw [← mul_sub,Pi.sub_apply]
  have hunit := Axial.unit_pos m r i
  have hp := Unit.p_pos b.free (m.u i)
  have hp' := Unit.p_pos b.free (s.n a.i)
  have hh : w.t i * s.n a.i ≤ a.j := w.lower i
  have hs' : w.t i ≤ a.step := (le_div_iff₀ (Nat.cast_pos.mpr (s.pos _))).mpr hh
  have hmark := a.placement hi hh (w.marks i)
  rw [Real.dist_eq,sub_zero,Axial.marked,he,Pi.sub_apply,
    (hl.subtract hf).smul _ _ hX,hv,abs_div,abs_mul,abs_mul,
    abs_of_pos hunit,abs_of_pos hp,abs_of_pos (inv_pos.mpr a.cost_pos)]
  refine lt_of_le_of_lt ?_ h₂
  have hh' : m.unit r i * level (s.β a.i) (4*a.j) ≤ B := by rw [hβ] at h₁; exact h₁
  refine le_trans ?_ (ratio_price a.cost_pos a.gain_pos hp' hp (w.pos i) a.step_pos a.local_pos
    hunit a.positive a.setup.window.pos hB
    (Unit.p_antitone b.free hn) a.selected.lower hs' hh' a.identity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmark (inv_pos.mpr a.cost_pos).le) hunit.le) hp.le

end Run
end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
