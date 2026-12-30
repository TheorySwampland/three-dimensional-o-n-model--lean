module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Slot
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The expectation of an input with fields and stress entries at separate
points. It is the limit of the tables of small scales, uniformly near every
separate configuration, and it is a continuous function of the points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ}

/-- Separate points beyond the input. -/
def Free₀ (R₀ : ℝ) (x : Config 2 n) : Prop := Function.Injective x ∧ ∀ k, x k ∈ beyond R₀

theorem free_open (R₀ : ℝ) (n : ℕ) : IsOpen {x : Config 2 n | Free₀ R₀ x} := by
  have h₁ : IsOpen {x : Config 2 n | ∀ k, x k ∈ beyond R₀} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k).norm
  exact (Planar.Stress.Fixed.Construction.isOpen_injective_config n).inter h₁

/-- The table of several marks, each at its own scale. -/
def array (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (e : Fin n → ℝ) (μ : Fin n → Mark) (x : Config 2 n) : Table :=
  ∏ k, place (x k) (seed Δ W (e k) (μ k))

/-- All scales tend to zero, independently of each other. -/
def fine (n : ℕ) : Filter (Fin n → ℝ) := Filter.pi fun _ => 𝓝[>] (0:ℝ)

instance fine_neBot : (fine n).NeBot := by
  unfold fine
  infer_instance

theorem fine_eventually {P : ℝ → Prop} (h : ∀ᶠ e : ℝ in 𝓝[>] 0, P e) : ∀ᶠ e in fine n, ∀ k, P (e k) :=
  eventually_all.mpr fun k => (tendsto_eval_pi (fun _ => 𝓝[>] (0:ℝ)) k).eventually h

theorem fine_diagonal : Tendsto (fun (e : ℝ) (_ : Fin n) => e) (𝓝[>] 0) (fine n) :=
  tendsto_pi.mpr fun _ => tendsto_id

/-- The expectation of the input with several marks. -/
def mean (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (μ : Fin n → Mark) (x : Config 2 n) : ℝ :=
  limUnder (fine n) fun e => Λ (array Δ W e μ x)

theorem place_place (v w : Point 2) (Z : Table) : place v (place w Z) = place (w + v) Z := by
  rw [place,place,place,push_push]
  have h : ((fun x : Point 2 => x + v) ∘ fun x => x + w) = fun x => x + (w + v) := funext fun x => add_assoc x w v
  rw [h]
  simp only [mul_one]

variable {hν : IsFreeBoundaryState betaChi ν} (S : Scene hν s T W κ M δ m X U K Λ)

include S

/-- The scales form a Cauchy net at a separate configuration. -/
theorem Scene.scales_cauchy (μ : Fin n → Mark) {x₀ : Config 2 n} (hx : Free₀ R₀ x₀) :
    Tendsto (fun q : (Fin n → ℝ) × (Fin n → ℝ) => Λ (∏ k, place (x₀ k) (seed Δ W (q.1 k) (μ k))) -
      Λ (∏ k, place (x₀ k) (seed Δ W (q.2 k) (μ k)))) (fine n ×ˢ fine n) (𝓝 0) := by
  obtain ⟨ρ,hρ,hsep,hfar⟩ := exists_apart hx.1 hx.2
  obtain ⟨A,hA,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  have hsmall : ∀ᶠ e in fine n, ∀ k, 0 < e k ∧ 2*e k < ρ := by
    refine fine_eventually (P := fun e => 0 < e ∧ 2*e < ρ) ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ/2 by positivity)] with e he using ⟨he.1,by linarith only [he.2]⟩
  have h₁ : ∀ᶠ q in fine n ×ˢ fine n, ∀ k, seed Δ W (q.1 k) (μ k) ∈ Clean (ball 0 ρ) :=
    (hsmall.prod_inl (fine n)).mono fun q h k => (hseed _ (h k).1 (h k).2 _).1
  have h₂ : ∀ᶠ q in fine n ×ˢ fine n, ∀ k, seed Δ W (q.2 k) (μ k) ∈ Clean (ball 0 ρ) ∧
      Priced hν F p Q (seed Δ W (q.2 k) (μ k)) ρ A :=
    (hsmall.prod_inr (fine n)).mono fun q h k => hseed _ (h k).1 (h k).2 _
  have h₃ : ∀ η > (0:ℝ), ∀ᶠ q in fine n ×ˢ fine n, ∀ k,
      Priced hν F p Q (seed Δ W (q.1 k) (μ k) - seed Δ W (q.2 k) (μ k)) ρ η := by
    intro η hη
    have h₀ : ∀ᶠ e₀ : ℝ in 𝓝[>] 0, 0 < e₀ := self_mem_nhdsWithin
    obtain ⟨e₀,h₃,h₄⟩ := (h₀.and (seed_compare S.templates S.raw S.probe S.cluster hρ hη)).exists
    have h₅ : ∀ᶠ e in fine n, ∀ k, 0 < e k ∧ e k ≤ e₀ := by
      refine fine_eventually (P := fun e => 0 < e ∧ e ≤ e₀) ?_
      filter_upwards [Ioo_mem_nhdsGT h₃] with e he using ⟨he.1,he.2.le⟩
    filter_upwards [h₅.prod_mk h₅] with q hq k
    exact h₄ _ _ (hq.1 k).1 (hq.1 k).2 (hq.2 k).1 (hq.2 k).2 _
  have h₄ := S.swap (l := fine n ×ˢ fine n) hρ hsep hfar hA (T₁ := fun q k => seed Δ W (q.1 k) (μ k))
    (T₂ := fun q k => seed Δ W (q.2 k) (μ k)) h₁ h₂ h₃
  exact h₄

/-- Small shifts at small scales change little. -/
theorem Scene.shift_small (μ : Fin n → Mark) {x₀ : Config 2 n} (hx : Free₀ R₀ x₀) :
    Tendsto (fun q : Config 2 n × (Fin n → ℝ) =>
      Λ (∏ k, place (x₀ k) (place (q.1 k - x₀ k) (seed Δ W (q.2 k) (μ k)))) -
        Λ (∏ k, place (x₀ k) (seed Δ W (q.2 k) (μ k)))) (𝓝 x₀ ×ˢ fine n) (𝓝 0) := by
  obtain ⟨ρ,hρ,hsep,hfar⟩ := exists_apart hx.1 hx.2
  obtain ⟨A,hA,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  obtain ⟨A',_,hseed'⟩ := seed_price S.raw S.probe S.cluster S.templates (show 0 < ρ/2 by positivity)
  have hsmall : ∀ᶠ e in fine n, ∀ k, (0 < e k ∧ 2*e k < ρ) ∧ 2*e k < ρ/2 := by
    refine fine_eventually (P := fun e => (0 < e ∧ 2*e < ρ) ∧ 2*e < ρ/2) ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ/4 by positivity)] with e he
      using ⟨⟨he.1,by linarith only [he.2,hρ]⟩,by linarith only [he.2]⟩
  have hq (k : Fin n) : Tendsto (fun q : Config 2 n × (Fin n → ℝ) => (q.1 k - x₀ k,q.2 k)) (𝓝 x₀ ×ˢ fine n)
      (𝓝 (0 : Point 2) ×ˢ 𝓝[>] 0) := by
    refine Tendsto.prodMk ?_ ((tendsto_eval_pi (fun _ => 𝓝[>] (0:ℝ)) k).comp tendsto_snd)
    have := (((continuous_apply k).tendsto x₀).comp (tendsto_fst (f := 𝓝 x₀) (g := fine n))).sub_const (x₀ k)
    rwa [sub_self] at this
  have hsnd : ∀ᶠ q : Config 2 n × (Fin n → ℝ) in 𝓝 x₀ ×ˢ fine n, ∀ k, (0 < q.2 k ∧ 2*q.2 k < ρ) ∧ 2*q.2 k < ρ/2 :=
    hsmall.prod_inr (𝓝 x₀)
  have hd : ∀ᶠ q : Config 2 n × (Fin n → ℝ) in 𝓝 x₀ ×ˢ fine n, ∀ k, ‖q.1 k - x₀ k‖ < ρ/2 := by
    refine eventually_all.mpr fun k => ?_
    have := ((tendsto_fst (f := 𝓝 (0 : Point 2)) (g := 𝓝[>] (0:ℝ))).comp (hq k)).norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  have h₁ : ∀ᶠ q : Config 2 n × (Fin n → ℝ) in 𝓝 x₀ ×ˢ fine n, ∀ k,
      place (q.1 k - x₀ k) (seed Δ W (q.2 k) (μ k)) ∈ Clean (ball 0 ρ) := by
    filter_upwards [hsnd,hd] with q h₂ h₃ k
    refine clean_mono ?_ (clean_place (q.1 k - x₀ k) (hseed' (q.2 k) (h₂ k).1.1 (h₂ k).2 (μ k)).1)
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_add_le _ _).trans_lt (by linarith only [hx,h₃ k])
  have h₂ : ∀ᶠ q : Config 2 n × (Fin n → ℝ) in 𝓝 x₀ ×ˢ fine n, ∀ k, seed Δ W (q.2 k) (μ k) ∈ Clean (ball 0 ρ) ∧
      Priced hν F p Q (seed Δ W (q.2 k) (μ k)) ρ A := hsnd.mono fun q h k => hseed _ (h k).1.1 (h k).1.2 _
  have h₃ : ∀ η > (0:ℝ), ∀ᶠ q : Config 2 n × (Fin n → ℝ) in 𝓝 x₀ ×ˢ fine n, ∀ k,
      Priced hν F p Q (place (q.1 k - x₀ k) (seed Δ W (q.2 k) (μ k)) - seed Δ W (q.2 k) (μ k)) ρ η := by
    intro η hη
    refine eventually_all.mpr fun k => ?_
    have h₄ := (hq k).eventually (S.shift hρ hη)
    exact h₄.mono fun q h => h (μ k)
  have h₄ := S.swap (l := 𝓝 x₀ ×ˢ fine n) hρ hsep hfar hA
    (T₁ := fun q k => place (q.1 k - x₀ k) (seed Δ W (q.2 k) (μ k))) (T₂ := fun q k => seed Δ W (q.2 k) (μ k)) h₁ h₂ h₃
  exact h₄

/-- The limit of small scales, uniformly near a configuration. -/
theorem Scene.joint (μ : Fin n → Mark) {x₀ : Config 2 n} (hx : Free₀ R₀ x₀) :
    Tendsto (fun q : Config 2 n × (Fin n → ℝ) => Λ (array Δ W q.2 μ q.1)) (𝓝 x₀ ×ˢ fine n) (𝓝 (mean Λ Δ W μ x₀)) := by
  let f (e : Fin n → ℝ) : ℝ := Λ (∏ k, place (x₀ k) (seed Δ W (e k) (μ k)))
  have hlim : ∃ y, Tendsto f (fine n) (𝓝 y) := by
    refine cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff.mpr ⟨fine_neBot,?_⟩)
    refine tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_
    have := (S.scales_cauchy μ hx).norm
    rw [norm_zero] at this
    exact this
  have hmean : Tendsto f (fine n) (𝓝 (mean Λ Δ W μ x₀)) := tendsto_nhds_limUnder hlim
  have h := (S.shift_small μ hx).add (hmean.comp (tendsto_snd (f := 𝓝 x₀) (g := fine n)))
  rw [zero_add] at h
  refine h.congr fun q => ?_
  have h₂ : ∏ k, place (x₀ k) (place (q.1 k - x₀ k) (seed Δ W (q.2 k) (μ k))) = array Δ W q.2 μ q.1 :=
    Finset.prod_congr rfl fun k _ => by rw [place_place,sub_add_cancel]
  rw [h₂]
  exact sub_add_cancel _ _

theorem Scene.limit (μ : Fin n → Mark) {x : Config 2 n} (hx : Free₀ R₀ x) :
    Tendsto (fun e => Λ (array Δ W e μ x)) (fine n) (𝓝 (mean Λ Δ W μ x)) := by
  have h₁ : Tendsto (fun e : Fin n → ℝ => (x,e)) (fine n) (𝓝 x ×ˢ fine n) := tendsto_const_nhds.prodMk tendsto_id
  have h₂ := Tendsto.comp (g := fun q : Config 2 n × (Fin n → ℝ) => Λ (array Δ W q.2 μ q.1)) (S.joint μ hx) h₁
  exact h₂

/-- The expectation is continuous at separate marks. -/
theorem Scene.continuousAt (μ : Fin n → Mark) {x₀ : Config 2 n} (hx : Free₀ R₀ x₀) :
    ContinuousAt (mean Λ Δ W μ) x₀ := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h₁ := (Metric.tendsto_nhds.mp (S.joint μ hx) (ε/2) (by positivity)).curry
  filter_upwards [h₁,(free_open R₀ n).eventually_mem hx] with x h₂ h₃
  have h₄ : dist (mean Λ Δ W μ x) (mean Λ Δ W μ x₀) ≤ ε/2 :=
    le_of_tendsto ((S.limit μ h₃).dist tendsto_const_nhds) (h₂.mono fun _ h => h.le)
  linarith only [h₄,hε]

/-- Tables of small scales converge uniformly on compact sets of separate
configurations. -/
theorem Scene.uniform (μ : Fin n → Mark) {L : Set (Config 2 n)} (hL : IsCompact L) (h : ∀ x ∈ L, Free₀ R₀ x)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ e in fine n, ∀ x ∈ L, |Λ (array Δ W e μ x) - mean Λ Δ W μ x| ≤ η := by
  have hloc (x₀ : Config 2 n) (hx : x₀ ∈ L) : ∀ᶠ q : Config 2 n × (Fin n → ℝ) in 𝓝 x₀ ×ˢ fine n,
      |Λ (array Δ W q.2 μ q.1) - mean Λ Δ W μ q.1| ≤ η := by
    have h₁ := Metric.tendsto_nhds.mp (S.joint μ (h x₀ hx)) (η/2) (by positivity)
    have h₂ := Metric.tendsto_nhds.mp ((S.continuousAt μ (h x₀ hx)).tendsto.comp
      (tendsto_fst (f := 𝓝 x₀) (g := fine n))) (η/2) (by positivity)
    filter_upwards [h₁,h₂] with q h₃ h₄
    have h₅ := dist_triangle_right (Λ (array Δ W q.2 μ q.1)) (mean Λ Δ W μ q.1) (mean Λ Δ W μ x₀)
    rw [Real.dist_eq] at h₅
    have h₆ : dist (mean Λ Δ W μ q.1) (mean Λ Δ W μ x₀) < η/2 := h₄
    linarith only [h₃,h₅,h₆]
  refine hL.induction_on (p := fun L => ∀ᶠ e in fine n, ∀ x ∈ L, |Λ (array Δ W e μ x) - mean Λ Δ W μ x| ≤ η)
    (.of_forall fun _ _ hx => hx.elim) (fun _ _ hs ht => ht.mono fun _ h x hx => h x (hs hx))
    (fun _ _ hs ht => ?_) fun x hx => ?_
  · filter_upwards [hs,ht] with e h₁ h₂ x hx using hx.elim (h₁ x) (h₂ x)
  · obtain ⟨pa,ha,pb,hb,hab⟩ := eventually_prod_iff.mp (hloc x hx)
    exact ⟨{x | pa x},mem_nhdsWithin_of_mem_nhds ha,hb.mono fun e he x hx => hab hx he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
