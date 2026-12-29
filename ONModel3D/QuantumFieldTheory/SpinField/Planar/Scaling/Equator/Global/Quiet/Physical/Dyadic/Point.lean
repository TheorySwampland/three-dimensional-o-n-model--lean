module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Opening
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Refining the mesh doubles the number of slots. On the same
physical sequence its difference is read from the first two
positive-base entries on the finer mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter MeasureTheory Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Plane (entropy)
open Loop (Weight patch)
open scoped Topology

private theorem lattice_dyadic (S : Finset Sweep.Site → ℝ) {R r : ℝ} {m : ℕ}
    (hg : ArcLoop.Gap (R+r) r) (hm : 0 < m) :
    Loop.Lattice.value S R r m - Loop.Lattice.value S R r (2*m) =
      16*m*(2*twin S (R+r) r (2*m) 1 + twin S (R+r) r (2*m) 2) := by
  have hm' : 0 < 2*m := by omega
  rw [Loop.Lattice.step S hg hm,
    Loop.Lattice.pair_eq S hg (Loop.Lattice.angle_pos hm).le (Loop.Lattice.angle_small hm),
    Quiet.twin_eq (k := 1) S hg hm' (by omega),
    Quiet.twin_eq (k := 2) S hg hm' (by omega)]
  norm_num only [Loop.Lattice.half_angle]
  rw [show 2 * (Loop.arc m / 2) = Loop.arc m by ring,
    show 4 * (Loop.arc m / 2) = 2 * Loop.arc m by ring]
  ring_nf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {P : Net H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {η : ℝ × ℝ → ℝ}

theorem Observation.dyadic (q : Observation ν Ω P t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) :
    let J := poleValue Ω (planeNet P)
    let K := increment Ω (planeNet P)
    ∀ᵐ κ ∂(Loop.Probe.distribution hw hn).toMeasure, ∀ m : ℕ, 0 < m →
      field J K m κ - field J K (2*m) κ = 16*m*(2*K (2*m) 1 κ + K (2*m) 2 κ) ∧
        0 ≤ field J K m κ - field J K (2*m) κ := by
  have hc : ∀ᵐ κ ∂(Loop.Probe.distribution hw hn).toMeasure,
      κ ∈ Ioo (1:ℝ) 2 → ContinuousAt (ring Ω (planeNet P)) κ := by
    apply label_ae hw hn hs
    exact (ring_exceptional q.unit q.planar q.exterior).mono fun _ h => not_imp.mp h
  have hl : ∀ᵐ κ ∂(Loop.Probe.distribution hw hn).toMeasure,
      ∀ m k : ℕ, Label Ω (planeNet P) (first m k) (last m k) κ :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun k =>
      label_ae hw hn hs (label_exceptional Ω (planeNet P) (first m k) (last m k))
  filter_upwards [Chart.label hw hn hs, hc, hl,
    label_ae hw hn hs (exceptional Ω (planeNet P) north south),
    label_ae hw hn hs (label_exceptional Ω (planeNet P) Physical.outer inner)]
    with κ hκ hc hl hquarter hpole
  intro m hm
  let S := entropy ν
  let J := poleValue Ω (planeNet P)
  let K := increment Ω (planeNet P)
  let r (i : ℕ) := exp (t i+0)
  have hg (i : ℕ) : ArcLoop.Gap (κ*r i+r i) (r i) :=
    ⟨exp_pos _,by linarith only [mul_lt_mul_of_pos_right hκ.1 (exp_pos (t i+0)), exp_pos (t i+0)]⟩
  have hJ := (q.pole_limit hκ hquarter (hc hκ) hpole 0).2
  have hK {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (ht : k+2 ≤ 12*m) :
      Tendsto (fun i => twin S (κ*r i+r i) (r i) m k) atTop (𝓝 (K m k κ)) :=
    (q.arc_limit hm hk ht hκ (hl m k) 0).2
  have hvalue {m : ℕ} (hm : 0 < m) :
      Tendsto (fun i => Loop.Lattice.value S (κ*r i) (r i) m) atTop (𝓝 (field J K m κ)) :=
    (tendsto_reading hJ (fun _ hk ht => hK hm hk ht)).congr fun i =>
      (Quiet.value (Plane.strip q.state).site (hg i) hm).symm
  have hm' : 0 < 2*m := by omega
  have h₁ := hK hm' (by decide : 0 < 1) (by omega)
  have h₂ := hK hm' (by decide : 0 < 2) (by omega)
  have he := ((h₁.const_mul 2).add h₂).const_mul (16*(m:ℝ))
  refine ⟨tendsto_nhds_unique ((hvalue hm).sub (hvalue hm'))
      (he.congr fun i => (lattice_dyadic S (hg i) hm).symm),?_⟩
  exact sub_nonneg.mpr (le_of_tendsto_of_tendsto' (hvalue hm') (hvalue hm) fun i =>
    Loop.Lattice.step_le (Plane.strip q.state).submod (hg i) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
