module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Shell

/-! A local test identity off finitely many magnetic positions extends
to any compact cutoff avoiding those positions. Successive local deletions
leave the charge unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open WardFlux (gate gate_one gate_near gate_smooth width width_tendsto)

theorem exists_bump {U : Set (Point 2)} (hU : U ∈ 𝓝 p) :
    ∃ g : Point 2 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ g =ᶠ[𝓝 p] (fun _ => 1) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun k => 2 * width k) atTop (𝓝 0) := by
    simpa only [mul_zero] using width_tendsto.const_mul 2
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hr).exists
  let u := fun z => 1 - gate k p z
  have hs : tsupport u ⊆ Metric.closedBall p (2*width k) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro z hz
    refine Metric.mem_closedBall.mpr (le_of_not_ge ?_)
    intro h'
    exact hz (by simp only [u, gate_one h', sub_self])
  refine ⟨u, contDiff_const.sub (gate_smooth _ _),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans ((Metric.closedBall_subset_ball hk).trans h), ?_⟩
  filter_upwards [gate_near k p] with z hz
  simp only [u, hz, Pi.zero_apply, sub_zero]

def LocalZero (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) : Prop :=
  ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m} {V : Point 2 → Point 2},
    Function.Injective y → ContDiff ℝ ∞ V → Killing V →
    ∀ p : Point 2, (∀ i, y i ≠ p) → ∃ U ∈ 𝓝 p,
      ∀ g : Point 2 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
        charge H τ l y V g = 0

theorem LocalZero.empty (hl : LocalZero H τ) (hj : PointSource.Joint ν Y H) :
    Empty H τ := by
  intro r l y V g hy hV hk hg hc hzero
  have hsep (i) : y i ∉ tsupport g := notMem_tsupport_iff_eventuallyEq.mpr (hzero i)
  have hflat {h : Point 2 → ℝ} (hh : tsupport h ⊆ tsupport g) : Flat y h :=
    fun i => ⟨0, notMem_tsupport_iff_eventuallyEq.mp (fun hi => hsep i (hh hi))⟩
  let P := fun s : Set (Point 2) =>
    ∀ f : Point 2 → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport g →
      ∃ h : Point 2 → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ tsupport f ∧
        Disjoint (tsupport h) s ∧ charge H τ l y V f = charge H τ l y V h
  have hp : P (tsupport g) := by
    apply IsCompact.induction_on (s := tsupport g) hc (p := P)
    · exact fun f hf _ => ⟨f,hf,Set.Subset.rfl,by simp,rfl⟩
    · intro s t hst ht f hf hs
      obtain ⟨u,hu,h₁,h₂,h₃⟩ := ht f hf hs
      exact ⟨u,hu,h₁,h₂.mono_right hst,h₃⟩
    · intro s t hs ht f hf h
      obtain ⟨u,hu,h₁,h₂,h₃⟩ := hs f hf h
      obtain ⟨w,hw,hw₁,hw₂,hw₃⟩ := ht u hu (h₁.trans h)
      exact ⟨w,hw,hw₁.trans h₁,Set.disjoint_union_right.mpr ⟨h₂.mono_left hw₁, hw₂⟩,
        h₃.trans hw₃⟩

    intro x hx
    have hd (i) : y i ≠ x := fun hi => hsep i (hi.symm ▸ hx)
    obtain ⟨U,hU,hz⟩ := hl l hy hV hk x hd
    obtain ⟨u,hu,hcu,hsu,h₁⟩ := exists_bump hU
    let s := {z : Point 2 | u =ᶠ[𝓝 z] (fun _ => 1)}
    refine ⟨s, mem_nhdsWithin_of_mem_nhds h₁.eventuallyEq_nhds, ?_⟩
    intro f hf hs
    let w := fun z => u z * f z
    have hw : ContDiff ℝ ∞ w := hu.mul hf
    have hwc : HasCompactSupport w := hcu.mul_right
    have hwf : tsupport w ⊆ tsupport f := tsupport_mul_subset_right
    have hfc : HasCompactSupport f :=
      IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hs
    have hwz := hz w hw hwc (tsupport_mul_subset_left.trans hsu)
    refine ⟨f-w, hf.sub hw, ?_, ?_, ?_⟩
    · refine closure_mono (show Function.support (f-w) ⊆ Function.support f from ?_)
      intro z hz hfz
      exact hz (by simp only [Pi.sub_apply, w, hfz, mul_zero, sub_self])
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      have he : u =ᶠ[𝓝 z] (fun _ => 1) := hz'
      apply notMem_tsupport_iff_eventuallyEq.mpr _ hz
      filter_upwards [he] with t ht
      simp only [Pi.sub_apply, w, ht, one_mul, sub_self, Pi.zero_apply]
    rw [charge_sub hj hy hV hf hfc (hflat hs) hw hwc (hflat (hwf.trans hs)), hwz, sub_zero]
  obtain ⟨u,_,hs,hd,he⟩ := hp g hg Set.Subset.rfl
  have hu (z : Point 2) : z ∉ tsupport u := fun hz => Set.disjoint_left.mp hd hz (hs hz)
  rw [he, charge]
  exact integral_eq_zero_of_ae (ae_of_all _ fun z => by
    change T H τ l y (weight V u z) z = 0
    rw [weight_zero (c := 0) V (notMem_tsupport_iff_eventuallyEq.mp (hu z)), T_zero])

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
