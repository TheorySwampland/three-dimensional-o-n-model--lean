module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far

/-! Local prediction with two overlapping white tables of constant rows.
The diameter threshold is chosen after the cap of the total precision,
for every arrangement of the cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter
open Recovery.Letter.White hiding Test
open scoped ENNReal Classical
open Pulse Block

section
variable {I : Type} [Fintype I] {C : I → Finset Site} {A B : Finset I}
    {ν : Grid.Law} {c v : Site} {L : ℕ} {M d : ℝ}
    {w : I → ℝ} {Y : Bool → Ramp.Panel} (h : Layered ν M d c L v C A B w Y)

omit [Fintype I] in
private theorem point_depends {S : Finset Site} (hc : ∀ i ∈ A, C i ⊆ S)
    (p : Row C A × Fin 2) : DependsOn (point C A w p) (S : Set Site) := by
  intro σ τ he
  unfold point pointReading site
  rw [he _ (hc _ p.1.1.property p.1.2.property)]

omit [Fintype I] in
private theorem both_eq (C : I → Finset Site) (A B : Finset I) (w : I → ℝ)
    (σ : SpinConfiguration 2) :
    Posterior.Precision.signal (both C A B w) σ =
      Sum.elim (Posterior.Precision.signal (point C A w) σ)
        (Posterior.Precision.signal (point C B w) σ) ∘ Equiv.sumProdDistrib _ _ _ := by
  funext p
  rcases p with ⟨p|p,a⟩ <;> rfl

include h

theorem Layered.split_info (hd : d ≤ 1) {J : Finset Site} (hJ : J ∈ pinsets v)
    (hs : ∀ u, Measurable (signal C w u)) :
    information c L (signal C w) hs v J ≤
      ENNReal.ofReal (difference (Block.law (center c L v) (5*width L)) (region c L J)
        (both C A B w) (point C A w) (matrix C A) / 2) +
      Band.info ν c L v J false (Y false) + Band.info ν c L v J true (Y true) := by

  let μ := Block.law (center c L v) (5*width L)
  have hx : ∀ i, Continuous (point C A w i) := continuous_pointReading _ _
  have hy : ∀ i, Continuous (point C B w i) := continuous_pointReading _ _
  have hg : ∀ i, Measurable (both C A B w i) :=
    fun i => (continuous_pointReading _ _ i).measurable
  have hp := private_bound μ (region c L J) (tile c L v) (Block.ring c L v)
    (centralBox c L v) (distantBox c L v) (T := signal C w) hg hx hy
    (point_depends h.inner) (point_depends h.outer) (Cell.ring_distant c L v)
    (matrix C A) (matrix C B) (off_diagonal C A) (off_diagonal C B)
    (diagonal_le C A) (diagonal_le C B) (orthogonal C h.separate)
    (Equiv.sumProdDistrib _ _ _) (both_eq C A B w) (joined_eq C w h.split h.separate)
  rw [information_eq c L (signal C w) hs v J (h.local_signal hd) hJ]
  exact hp.trans (add_le_add (add_le_add le_rfl (h.inner_info hJ)) (h.outer_info hJ))
end

variable {ν : Grid.Law} {η K M ε : ℝ}

theorem layered_uniform (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) K r)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ᶠ L : ℕ in atTop, ∀ {I : Type} [Fintype I] {c v : Site}
      {C : I → Finset Site} {A B : Finset I} {w : I → ℝ} {Y : Bool → Ramp.Panel},
      Layered ν M d c L v C A B w Y → ∀ J ∈ pinsets v,
        difference (Block.law (center c L v) (5 * width L)) (region c L J)
          (both C A B w) (point C A w) (matrix C A) / 2 ≤ ε := by
  obtain ⟨F,hF,hfar⟩ := Far.estimate hν ht
  have henv := Cost.envelope_regular hν ht hη hK hg hM
  obtain ⟨u,hu,hbill⟩ := Cost.block_bill hν henv hM (show 0 < ε/4 by positivity)
  let a := min 1 u
  have ha : 0 < a := lt_min one_pos hu
  have ha' : a ≤ 1 := min_le_left ..
  let P := Error.price F a
  have hP : 0 < P := Error.price_pos hF ha
  obtain ⟨k,hk,h₀⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (P*M*(4/a)^3)).eventually_le_const hε).and
    (eventually_gt_atTop 0)).exists
  let d := min (a/128) (1/(k:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hs : d ≤ a/128 := min_le_left ..
  have hk' : d ≤ 1/(k:ℝ) := min_le_right ..
  have hw : Tendsto (fun L : ℕ => a * (width L : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop ha (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (f := fun L : ℕ => L) (fun L => by unfold width; omega) tendsto_id

  refine ⟨d,hd,hs.trans (by linarith),?_⟩
  filter_upwards [hbill,hw.eventually_ge_atTop 4] with L hb hl
  intro I _ c v C A B w Y h J hj
  let W := width L
  let S := region c L J
  have hclose (p q : Coordinate C A B) (_ : position C A B p ∉ S)
      (hp : mask C A B S (a*W) p q = true) :
      Cost.Near S (u*W) (position C A B p) (position C A B q) := by
    have hv : a * (W:ℝ) ≤ u * W :=
      mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)
    rcases mask_near (show 0 ≤ a * (W:ℝ) by positivity) (h.diameter hs) p q hp with
      ⟨x,hx,he⟩ | he
    · exact .inl ⟨x,hx,he.trans (by linarith only [hv])⟩
    exact .inr (he.trans (by linarith only [hv]))
  have he := hb c v J hj (position C A B) (amplitude C A B w) (mask C A B S (a*W))
    h.position_inside h.position_twice (fun i => (h.positive _).le)
    (fun i => h.bound _) hclose
  obtain ⟨h₁,h₂,h₃⟩ := Block.cutoff_bounds ha ha' hl
  have ht' := Block.approximation hν hP hM h₁ h₂ h₃ hk
  refine (div_le_iff₀ zero_lt_two).mpr
    ((h.defect_bound hν hfar hF hM ha ha' h₀ hl hs hk' S).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) ht').trans_eq (by ring)
theorem layered_estimate {ν : Grid.Law} {η K : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) K r)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L : ℕ in atTop, ∀ {I : Type} [Fintype I] {c v : Site}
       {C : I → Finset Site} {A B : Finset I} {w : I → ℝ} {Y : Bool → Ramp.Panel},
       Layered ν M d c L v C A B w Y → ∀ J ∈ Block.pinsets v,
       ∀ hs : ∀ u, Measurable (signal C w u),
       ENNReal.ofReal (Block.meanGap c L (signal C w) hs v J ^ 2) ≤
         2 * (ENNReal.ofReal ε + Block.Band.info ν c L v J false (Y false) +
           Block.Band.info ν c L v J true (Y true)) := by
  obtain ⟨d,hd,hd',hu⟩ := layered_uniform hν ht hη hK hg hM hε
  refine ⟨d,hd,?_⟩
  filter_upwards [hu] with L hL
  intro I _ c v C A B w Y h J hJ hs
  refine (Block.meanGap_square c L (signal C w) hs v J).trans ?_
  exact mul_le_mul_right ((h.split_info hd' hJ hs).trans
    (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (hL h J hJ)) le_rfl) le_rfl)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
