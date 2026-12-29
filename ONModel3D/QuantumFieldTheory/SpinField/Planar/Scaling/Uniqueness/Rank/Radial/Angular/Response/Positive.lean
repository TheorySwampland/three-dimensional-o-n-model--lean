module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Detection
import Mathlib.Tactic.Module

/-! A nonnegative incoming test can be confined to any neighborhood
of a fixed radial word. Contracting that test gives the original label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory Stress QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Geometry Stress.Insertion.Radial
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Fourier (cosine Label)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ s : ℝ} {n : ℕ} {ι : Type*} {l : Filter ι}
    {A : Data ι} {x : Magnetic K Δ}

private theorem point_continuousAt (g : Geometry K Δ) (q : Fin n → Bool)
    {a : Config 2 n} (ha : Good a) : ContinuousAt (point K Δ q) a := by
  change Tendsto (point K Δ q) (𝓝 a) (𝓝 (point K Δ q a))
  simp only [point,cosine]
  refine (tendsto_finsetProd Finset.univ fun i _ => mass_limit tendsto_id ha Δ i).smul ?_
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  exact tendsto_const_nhds.smul (state_smooth g.conformal j ha).continuousAt.tendsto

private theorem good_smul (hs : UnitRadius s) (a : Sheet) : Good (s • a.z) := by
  let T := Lattice.Track.fixed (1:ℝ) a Unit
  exact (T.rescale zero_lt_one hs.1 hs.2).good ()

theorem Source.positive_value [l.NeBot] (h : Source l A x) (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (hs : UnitRadius s) (a : Sheet) :
    p.Positive hu s x (a.value K Δ) := by
  intro W κ hκ hκs t
  let X := Double.wedge (vacuum K Δ) x
  let z₀ := s • a.z
  let F (z : Config 2 a.n) := ⟪X,p.insertion hu W hκ t
    (Double.wedge (vacuum K Δ) (point K Δ a.q (s⁻¹ • z)))⟫_ℝ
  have hb : s⁻¹ • z₀ = a.z := inv_smul_smul₀ hs.1.ne' _
  have he : F z₀ =
      ⟪X,p.insertion hu W hκ t (Double.wedge (vacuum K Δ) (a.value K Δ))⟫_ℝ := by
    dsimp only [F]
    rw [hb,point_value]
  by_contra! hn
  have hn₀ : F z₀ < 0 := he.trans_lt hn
  have hf : ContinuousAt F z₀ := by
    have hp : Tendsto (fun z : Config 2 a.n => point K Δ a.q (s⁻¹ • z))
        (𝓝 z₀) (𝓝 (point K Δ a.q (s⁻¹ • z₀))) := by
      rw [hb]
      have hd : Tendsto (fun z : Config 2 a.n => s⁻¹ • z) (𝓝 z₀) (𝓝 (s⁻¹ • z₀)) :=
        (continuous_id.const_smul s⁻¹).tendsto z₀
      rw [hb] at hd
      exact (point_continuousAt p.geometry a.q a.good).tendsto.comp hd
    exact tendsto_const_nhds.inner ((p.insertion hu W hκ t).continuous.tendsto _
      |>.comp (Double.wedge_limit tendsto_const_nhds hp))
  let U : Set (Config 2 a.n) := (interior {z | F z < F z₀ / 2} ∩
    ({z | Good z} ∩ (fun z => s⁻¹ • z) ⁻¹' {z | Good z})) ∩ Metric.ball z₀ 1
  have hU : IsOpen U := ((isOpen_interior.inter ((good_open _).inter
    ((good_open _).preimage (continuous_id.const_smul s⁻¹))))).inter Metric.isOpen_ball
  have hz₀ : z₀ ∈ U := by
    refine ⟨⟨mem_interior_iff_mem_nhds.mpr ?_,good_smul hs a,?_⟩,Metric.mem_ball_self zero_lt_one⟩
    · exact hf.tendsto.eventually_lt_const (by linarith)
    change Good (s⁻¹ • z₀)
    rw [hb]
    exact a.good
  have hUc : IsCompact (closure U) := (isCompact_closedBall z₀ 1).of_isClosed_subset
    isClosed_closure (closure_minimal (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall)
  obtain ⟨v,hV,hv₁,hv₀⟩ := exists_tsupport_one_of_isOpen_isClosed hU hUc
    (isClosed_singleton (x := z₀)) (Set.singleton_subset_iff.mpr hz₀)
  have hv : WindowWeight ⇑v := ⟨v.continuous,hUc.of_isClosed_subset (isClosed_tsupport _)
    (hV.trans subset_closure),fun z hz j => ⟨(hV hz).1.2.1.2.1 j,(hV hz).1.2.1.2.2 j⟩⟩
  have hg : ∀ z ∈ tsupport ⇑v, Good z := fun z hz => (hV hz).1.2.1
  have hc : ∀ z, v z * cylinder (Lattice.Zone.ofWindow W) (κ := κ) x a.q t z = v z * F z := by
    intro z
    by_cases hz : z ∈ tsupport ⇑v
    · let b : Sheet := ⟨a.n,a.q,s⁻¹ • z,(hV hz).1.2.2⟩
      have hb' : s • b.z = z := smul_inv_smul₀ hs.1.ne' _
      have hc := cylinder_eq p hu W hκ x hs b t
      change cylinder (Lattice.Zone.ofWindow W) (κ := κ) x a.q t (s • b.z) =
        ⟪X,p.insertion hu W hκ t (Double.wedge (vacuum K Δ) (b.value K Δ))⟫_ℝ at hc
      rw [hb',← point_value b] at hc
      exact congrArg (v z * ·) hc
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hp := h.polynomial_nonneg (Z := Lattice.Zone.ofWindow W) (hκ := hκ) (q := a.q)
    p.geometry (hκs.trans interior_subset) hv (fun z => (hv₀ z).1) hg t
  simp_rw [hc] at hp
  have hi : Integrable (fun z => v z * F z) :=
    (h.polynomial (Z := Lattice.Zone.ofWindow W) (hκ := hκ) (q := a.q) p.geometry
      (hκs.trans interior_subset) hv hg t).integrable.congr (.of_forall hc)
  have hvp : 0 < ∫ z, v z :=
    v.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hv.compact
      (fun z => (hv₀ z).1) (x := z₀) ((hv₁ (Set.mem_singleton z₀)).trans_ne one_ne_zero)
  have hle : (∫ z, v z * F z) ≤ (F z₀ / 2) * ∫ z, v z := by
    rw [← integral_const_mul]
    refine integral_mono hi
      ((v.continuous.integrable_of_hasCompactSupport hv.compact).const_mul _) fun z => ?_
    by_cases hz : z ∈ tsupport ⇑v
    · rw [mul_comm (F z₀ / 2)]
      exact mul_le_mul_of_nonneg_left (interior_subset (hV hz).1.1).le (hv₀ z).1
    simp [image_eq_zero_of_notMem_tsupport hz]
  exact (hp.trans hle).not_gt (mul_neg_of_neg_of_pos (by linarith) hvp)

theorem Source.positive [l.NeBot] (h : Source l A x) (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (hs : 0 < s) (hs' : s < 1/4) (a : Sheet) :
    p.Positive hu s x (cosine K Δ a.z a.q) := by
  intro W κ hκ hκs t
  have hp := h.positive_value (s := s) p hu ⟨hs,hs'.le.trans (by norm_num : 1/4 ≤ (1:ℝ))⟩ a W hκ hκs t
  have he (c : ℝ) (y : Magnetic K Δ) :
      Double.wedge (vacuum K Δ) (c • y) = c • Double.wedge (vacuum K Δ) y := by
    simp only [Double.wedge,Double.simple,TensorProduct.tmul_smul,← TensorProduct.smul_tmul',
      UniformSpace.Completion.coe_smul]
    module
  rw [Sheet.value_eq,he,map_smul,real_inner_smul_right] at hp
  exact (mul_nonneg_iff_of_pos_left (Lattice.sheet_mass_pos Δ a)).mp hp

theorem Source.label_zero [l.NeBot] (h : Source l A x) (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (hs : 0 < s) (hs' : s < 1/4) (a : Label 0) :
    p.Positive hu s x (a.read K Δ) :=
  h.positive p hu hs hs' ⟨2*(0+1),a.q,a.p,a.good⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
