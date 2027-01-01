module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Menu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A renewal on the original letters stops one level earlier than the
ordinary private renewal. Its enlarged chart still fits the same profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Sample Profile reach reach_enlarges reach_add)
open Reference Carrier NonGaussian
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
variable {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {m v R : ℕ}
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ : ℝ} {o : Shield.Lattice.Space} {a : Sample B m} {p : Profile ν ρ κ δ a.depth}

theorem farther (m j k C : ℕ) (h : j ≤ k) : Joining.Experiment.reach m j C ≤ Joining.Experiment.reach m k C := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm j n,reach_add]
  exact reach_enlarges ..

theorem shallow (hm : 0 < m) (hR : 100 ≤ R)
    (hr : Regular (a.layout.grow (a.depth+1)))
    (hf : Profile.Ready a p 0 (cube o v R))
    (K : ℕ → Site → Word B m → Law B) :
    Lattice.Source (L := a.layout.grow (a.depth+1)) (a.restart ρ.kernel K).rows p
      a.depth v R o a.readers.pins := by
  have he := farther m a.depth (a.depth+1+0) (cube o v R) (by omega)
  have ht (i : ℕ) : depthBox m (a.depth+1) (cube o v R) (i+1) ≤
      Joining.Experiment.reach m (a.depth+1+0-i) (cube o v R) :=
    farther _ _ _ _ (by omega)
  refine ⟨?_,a.reads _ _,le_trans (by omega) hf.height,le_rfl,
    fun i hi z hz => hf.node (by omega) z (Critical.Cut.box_subset (ht i) hz),
    fun i hi z hz => hf.actual K hr hi z (Critical.Cut.box_subset (ht i) hz),
    fun i hi z hz => hf.placed K hr (by omega) z (Critical.Cut.box_subset (ht i) hz),
    fun z hz d => (hf.bottom K z (Critical.Cut.box_subset he hz) d).2⟩
  refine inhabited_scene hm hR hr (a.layout.grow_separate a.separate _)
    ?_ ?_ (fun z hz d => (hf.bottom K z (Critical.Cut.box_subset he hz) d).1) a.readers.disjoint
  · exact fun z hz => hf.node (by omega) z (Critical.Cut.box_subset (reach_enlarges ..) hz)
  refine Subset.trans (Critical.Cut.box_subset ?_) hf.localBox.region
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! Use the same small error for marked and unmarked queries.
The first comparison uses radius R while the renewal uses 8R. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Filter NonGaussian
open Real (exp)
open Frontier.Letter.Physical (loss loss_nonneg)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m n R : ℕ} {η χ c b s ε : ℝ}

def charge_mono {θ ε' : ℝ} (h : Charge ν η R θ ε) (he : ε ≤ ε') :
    Charge ν η R θ ε' where
  t := h.t
  lower := h.lower
  upper := h.upper
  positive := h.positive
  error := h.error.trans_le he
  raw := by
    obtain ⟨a,d,f,ha,hb,hc⟩ := h.raw
    exact ⟨a,d,f,ha,hb,hc.trans he⟩
  grade := by
    obtain ⟨a,d,f,ha,hb,hc,hd,hf⟩ := h.grade
    exact ⟨a,d,f,ha,hb,hc,hd.trans he,hf.trans he⟩

def Clean (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (R : ℕ) (ε : ℝ) : Prop :=
  ∃ δ A c : ℝ, Scene.BasePrice ν δ A c ∧ 0 < A ∧ η ≤ δ ∧
    8/theta R*(A*(1+(R:ℝ))^2*exp (-(c*R))) ≤ ε

theorem basic (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ η ≤ δ,
      Clean ν η R (exp (-(b*(8*R:ℕ)))) ∧
      Nonempty (Charge ν η (8*R) (theta (8*R:ℕ)) (exp (-(b*(8*R:ℕ))))) := by
  obtain ⟨δ₁,b₁,hδ,hb,h⟩ := Lattice.charge hν
  obtain ⟨δ₂,A,c,hδ',hA,hc,h'⟩ := Scene.base_price hν
  let b := min b₁ (c/20)
  have hb' : 0 < b := lt_min hb (by positivity)
  have he : 10*(2*b) ≤ c := by linarith only [show b ≤ c/20 from min_le_right ..]
  have ht (k : ℕ) (hk : 0 < k) : Tendsto (fun R : ℕ => k*R) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R hk) tendsto_id
  refine ⟨min δ₁ δ₂,b,lt_min hδ hδ',hb',?_⟩
  filter_upwards [(ht 8 (by decide)).eventually h,
    (ht 4 (by decide)).eventually (Lattice.read_price hA (by positivity : 0 < 2*b) he),
    eventually_gt_atTop 0] with R hR hcost hpos
  intro η hη
  refine ⟨⟨δ₂,A,c,h',hA,hη.trans (min_le_right ..),?_⟩,
    ⟨charge_mono (hR _ (hη.trans (min_le_left ..))).some
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (show b ≤ b₁ from min_le_left ..) (Nat.cast_nonneg _))))⟩⟩
  have hu := hcost.1
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4),
    show 2*b*((4*R:ℕ):ℝ) = b*((8*R:ℕ):ℝ) by push_cast; ring] at hu
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hu
  rw [theta,theta,one_div,one_div,div_inv_eq_mul,div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
