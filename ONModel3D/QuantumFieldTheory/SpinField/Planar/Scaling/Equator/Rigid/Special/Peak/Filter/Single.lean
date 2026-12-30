module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Scalar
import Mathlib.Tactic.Linarith

/-! Combine the scalar and vector estimates on one realization. The same
wall multiplier works for every direction, reading and curl tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter NonGaussian Stress.Fixed Stress.Fixed.Construction.Mesh
open scoped Topology

variable {ν : Grid.Law} {u : Ultrafilter ℕ} {s : ℕ → ℝ}
    {L p q A δ : ℝ}

private theorem residual (hν : IsFreeBoundaryState betaChi ν)
    {r : ℝ} (hr : 2 ≤ r) {V : Fin 3 → Observable} (hv : Trial ν r V) {Z : Observable}
    (hZ : Reading ν (r/4) Z) (h : prediction Z ⌊r⌋₊ + m r (grad r Z) ≤ A) :
    (∀ j, Reading ν r ((V - grad r Z) j)) ∧ m r (V - grad r Z) ≤ 1+A := by
  have hg (i) := hZ.grad hν (by linarith only [hr]) r i
  refine ⟨fun j => ((hv.reading j).mono (by linarith only [hr])).sub
    ((hg j).mono (by linarith only [hr])), ?_⟩
  exact (m_sub_le (fun i => (hv.reading i).bounded) (fun i => (hg i).bounded) r).trans
    (add_le_add hv.unit.le ((le_add_of_nonneg_left (prediction_nonneg ..)).trans h))

private theorem comparison (ν : Grid.Law) (ht : Current.BoundedTwist) :
    ∃ D > (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ B ≥ (1:ℝ), ∀ V : Fin 3 → Observable,
      (∀ i, Reading ν (r/2) (V i)) → m (B*r) V ≤ D * m r V := by
  obtain ⟨D,hD,hd⟩ := m_transfer ν ht
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop 0] with r hr hr' B hB V hV
  exact hr V (fun i => (hV i).mono (by linarith only [hr'])) _ (le_mul_of_one_le_left hr' hB)

theorem MirrorLaws.single (h : MirrorLaws ν u s L p q A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hu : (u : Filter ℕ) ≤ atTop) (hs : Tendsto s u atTop) :
    ∃ δ > (0:ℝ), ∀ᶠ B : ℝ in atTop, ∃ C > (0:ℝ), ∀ᶠ i in u, Scaled ν (s i) B δ C := by
  have hp := h.polar_gap
  have hq := h.closed_gap
  let δ := min (p-2) (q-4) / 8
  have hδ : 0 < δ := by
    unfold δ
    exact div_pos (lt_min (sub_pos.mpr hp) (sub_pos.mpr hq)) (by norm_num)
  have hd : 2 + 4*δ < p := by unfold δ; linarith only [hp,min_le_left (p-2) (q-4)]
  have hd' : 4 + 4*δ < q := by unfold δ; linarith only [hq,min_le_right (p-2) (q-4)]
  have h₁ := decay_small hν ht hs h.radius (by linarith only [hp] : 0 ≤ p) hd h.bound 1
  have h₂ := decay_small hν ht hs h.radius (by linarith only [hq] : 0 ≤ q) hd' h.bound (1+A)
  obtain ⟨D,hD,hcomp⟩ := comparison ν ht
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1, scalar hν ht,h₁,h₂] with B hB hsca hpolar hclosed
  have hB' := zero_lt_one.trans_le hB
  have hv : ∀ᶠ i in u, ∀ V, Trial ν (s i) V → m (B*s i) V ≤ B^(-2-4*δ) := by
    apply uniform_polar
    intro V hV
    rw [show -2-4*δ = -(2+4*δ) by ring]
    refine hpolar V ?_ (h.polar V hV)
    filter_upwards [hV,hs.eventually_ge_atTop 0] with i hi hi'
    exact ⟨fun j => (hi.reading j).mono (by linarith only [hi']), hi.unit.le⟩
  obtain ⟨C,hC,hc⟩ := uniform_curl (ν := ν) (s := s) (B := B) (δ := δ) (A := A) hu (by
    intro V e hV he
    obtain ⟨Z,hZ,hz⟩ := h.primitive V e hV he
    have hm := hclosed (fun i => V i - grad (s i) (Z i)) (by
      filter_upwards [hV,hZ,hs.eventually_ge_atTop 2] with i hi hj hi'
      exact residual hν hi' hi.1 hj.1 hj.2.2) hz
    filter_upwards [hZ,hm] with i hi hj
    exact ⟨Z i,hi.1,hi.2.1,hi.2.2,by rwa [show -4-4*δ = -(4+4*δ) by ring]⟩)
  obtain ⟨F,_,hf⟩ := hsca
  let K := max C (D*C)
  refine ⟨max K F, hC.trans_le ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  filter_upwards [hv,hc,hs.eventually hf,hs.eventually hcomp] with i hi hj hk hl
  refine ⟨?_,?_,polar_of_trial (hl B hB) hi⟩
  · intro V hV hp e he hcur
    obtain ⟨Z,hZ,hσ,ha,hb⟩ := splits_of_trial hB' hC hD (hl B hB) hj V hV hp e he hcur
    exact ⟨Z,hZ,hσ,ha.trans (mul_le_mul_of_nonneg_right (le_max_left K F) (m_nonneg ..)),
      hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left K F) he))⟩
  intro X hX
  exact (hk X hX).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_right K F) (m_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
