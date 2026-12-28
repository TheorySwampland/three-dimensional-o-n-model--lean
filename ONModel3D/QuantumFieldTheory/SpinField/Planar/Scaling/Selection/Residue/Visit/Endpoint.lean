module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Along

/-! Identify the same two endpoints for the letters, the projected
polynomials and the magnetic column. The displacement used at the
stationary law is independent of any path speed estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Selection.Path
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {π : (ι → ℝ) → X}
    {l : Filter ℕ} {A : Operator E T} {k : ℕ}
    {Y : ℕ → FormalMultilinearSeries ℝ E V} {g : ℕ → FormalMultilinearSeries ℝ E E}
    {y : ℕ → ι → ℝ} {i : ℕ → ι}

def start (π : (ι → ℝ) → X) (y : ℕ → ι → ℝ) (i : ℕ → ι) (n : ℕ) : X :=
  π (axis (y n) (i n) 0)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {h : X → H}
    {α : ι →₀ ℕ} {r K L : ℝ}

omit [NormedSpace ℝ X] in
theorem start_stationary (hh : Principal (h ∘ π) α r K)
    (hπ : ContinuousAt π 0) (h₀ : π 0 = 0)
    (hy : Tendsto y l (𝓝 0)) (hs : ∀ᶠ n in l, Smallest α (y n) (i n)) :
    Tendsto (start π y i) l (𝓝 0) ∧ ∀ᶠ n in l, h (start π y i n) = 0 := by
  have hn := hy.norm
  rw [norm_zero] at hn
  have ht : Tendsto (fun n => axis (y n) (i n) 0) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => axis_norm _ _ (Set.left_mem_Icc.mpr zero_le_one)) hn)
  have he := hπ.tendsto
  rw [h₀] at he
  refine ⟨he.comp ht, ?_⟩
  filter_upwards [hs, hn.eventually_le_const hh.radius] with n hi hyr
  exact hh.start hi.1 hyr

namespace ReferenceData

variable {x : ℕ → E} {ψ : E → X} {φ : ℕ → FormalMultilinearSeries ℝ X E}

omit [Fintype ι] [DecidableEq ι] in
theorem base_limit (ht : Tendsto (fun n => origin (Y n)) l (𝓝 (S.Z 0)))
    (hx : ∀ᶠ n in l, x n = S.detector (origin (Y n) - S.Z 0)) :
    Tendsto x l (𝓝 0) := by
  have he := (S.detector.continuous.tendsto _).comp (ht.sub_const (S.Z 0))
  rw [sub_self, map_zero] at he
  exact he.congr' (hx.mono fun _ h => h.symm)

omit [Fintype ι] in
theorem alignment (h₀ : π 0 = 0) (hψ : ∀ᶠ p in 𝓝 0, magnetic S.detector S.Z (ψ p) = p)
    (ht : Tendsto (fun n => origin (Y n)) l (𝓝 (S.Z 0)))
    (hx : ∀ᶠ n in l, x n = S.detector (origin (Y n) - S.Z 0))
    (hy : ∀ᶠ n in l, π (y n) = ψ (x n)) (i : ℕ → ι) (k : ℕ)
    (φ : ℕ → FormalMultilinearSeries ℝ X E) (g : ℕ → FormalMultilinearSeries ℝ E E) :
    ∀ᶠ n in l, Meet.OnPath (S.family π k Y g y i n) k (Y n) (g n) (S.Z (start π y i n))
      (Meet.offset S.detector (fun j => (Y j).comp (φ j)) (S.Z ∘ start π y i) n) := by
  filter_upwards [hx, hy, (base_limit ht hx).eventually hψ] with n hm hl hp
  rw [Meet.offset, Function.comp_apply, FormalMultilinearSeries.comp_coeff_zero']
  exact S.onPath π k (Y n) (g n) (y n) (i n) h₀ (by rw [hl, hp, hm])

variable [CompleteSpace U] [CompleteSpace E]

theorem chart
    (hc : ArcTest l S.P S.jacobian (S.L ∘ S.Z) S.f (S.W ∘ S.Z) (S.D ∘ S.Z))
    (hz : AnalyticAt ℝ S.Z 0) (hf : AnalyticAt ℝ S.f 0)
    (hw : AnalyticAt ℝ S.W (S.Z 0)) (hd : AnalyticAt ℝ S.D (S.Z 0))
    (hL : 0 ≤ L) (hl : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ L * ‖S.f x‖ ∧ ‖S.f x‖ ≤ L * ‖h x‖)
    (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0)
    {b : (ι → ℝ) → H} (hα : α ≠ 0) (hb : ContinuousAt b 0) (hn : b 0 ≠ 0)
    (he : (h ∘ π) =ᶠ[𝓝 0] fun y => mono α y • b y) :
    ∃ r K, Regular l (S.frame π) (h ∘ π) α r K :=
  hc.chart S.rows ((S.L.analyticAt _).comp hz) hf (hw.comp hz) (hd.comp hz)
    hL hl hπ h₀ hα hb hn he

end ReferenceData
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
