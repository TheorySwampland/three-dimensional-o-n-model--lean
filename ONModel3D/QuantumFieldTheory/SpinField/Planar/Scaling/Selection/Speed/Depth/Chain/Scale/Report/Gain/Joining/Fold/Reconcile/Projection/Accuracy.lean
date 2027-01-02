module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Stronger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Algebra
import Mathlib.Tactic.Positivity

/-! Compare each coefficient of the observed table with the actual
finite-depth reading. The change of the constant term is included and
inactive labels on both sides are zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Network Finset WordJet PowerSeries Real
open Meet (PositiveScale)
open Meet.Weight (threshold actual start start_mono Room)
open Selection.Path.Series (Family)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {g : Filter ℕ} {w J A : ℕ → ℝ} {N : ℕ → ℕ} {F : Flow.Frame κ}
    {u : Flow.Wide} {G : Arm.Rate} {K H : ℝ} {z : ℕ → Table.Map F.Tone}
    {r : ℕ → F.Tone → ℝ} {p : ℕ → ℕ → F.Tone → X → Direction}

def masked (F : Flow.Frame κ) (u : Flow.Wide) (A : ℕ → ℝ) (N : ℕ → ℕ)
    (p : ℕ → ℕ → F.Tone → X → Direction) (s i : ℕ) (x : X) (t : F.Tone) :=
  if F.size t ≤ A s then (Layer.load F u.val t)⁻¹ * coeff i (p s (N s) t x) else 0

theorem normalize (hr : Room g w A N) (hF : 1 ≤ F.cost) (u : Flow.Wide)
    {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∀ᶠ s in g, ∀ t, F.size t ≤ A s → ∀ z : ℝ, |z| ≤ exp (L * F.size t - c*N s) →
      |(Layer.load F u.val t)⁻¹ * z| ≤ exp (-(c/2)*N s) := by
  have hq := Flow.markPrice_pos F.ratio.property
  obtain ⟨D,hD,h⟩ := Arm.allowance F hF hq hc L
  filter_upwards [hr.depths D hD] with s hs t ht z hz
  rw [← Real.norm_eq_abs]
  exact Layer.normalize_drop (Layer.price_le F.cost_pos.le le_rfl hq.le le_rfl)
    u.nonneg (exp_pos _).le (x := z)
    (by rw [Real.norm_eq_abs]; exact hz.trans (h t _ ((start_mono hD ht).trans hs)))

variable {Λ Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    {b : Module.Basis (Fin m) ℝ X} {f : Fin m → MvPowerSeries (Fin m) ℂ}
    {φ : X → Y} {Z : X → Table.Map F.Tone} {read : Λ → X} {step : Λ → Λ}
    {d : ℕ → X} {v : Family ℕ X X}

theorem accuracy (e : Coupling.Observed g w J F u r z p K b f φ Z read step d v)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hF : 1 ≤ F.cost)
    (hs : Arm.Stage g F (Meet.Weight.threshold w J) (actual w J) p r G K H) (k : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ s in g, ∀ i ≤ k, ∀ (x : X) t,
      |e.raw s i (fun _ => x) t - masked F u (Meet.Weight.threshold w J) (actual w J) p s i x t| ≤
        exp (-c * actual w J s) := by
  obtain ⟨c,hc,L,ha⟩ := hs.actual
  have hr := Coupling.graph_room hw hJ
  refine ⟨c/2,half_pos hc,?_⟩
  suffices h : ∀ᶠ s in g, ∀ i ∈ range (k+1), ∀ (x : X) t,
      |e.raw s i (fun _ => x) t - masked F u (Meet.Weight.threshold w J) (actual w J) p s i x t| ≤
        exp (-(c/2) * actual w J s) from
    h.mono fun _ hh i hi => hh i (mem_range_succ_iff.mpr hi)
  apply (eventually_all_finset _).mpr
  intro i _
  by_cases hi : i = 0
  · subst i
    filter_upwards [ha,hs.graded,hr.depths K hs.initial,e.records.active,e.records.zero,
      normalize hr hF u hc L] with s h₁ h₂ h₃ h₄ h₅ h₆ x t
    have he : e.raw s 0 (fun _ => x) = z s := by
      rw [show (fun _ : Fin 0 => x) = fun _ => 0 from Subsingleton.elim _ _]
      exact e.base s
    rw [he,masked]
    rcases le_or_gt (F.size t) (Meet.Weight.threshold w J s) with ht|ht
    · have ht' := h₂ t ht _ (mem_Icc.mpr ⟨(start_mono hs.initial ht).trans h₃,le_rfl⟩)
      rw [ite_eq_left ht,h₄ t ht,← mul_sub]
      apply h₆ t ht
      rw [abs_sub_comm,coeff_zero_eq_constantCoeff_apply,ht'.fixed,
        ← coeff_zero_eq_constantCoeff_apply]
      exact h₁ t ht
    rw [ite_eq_right (not_le.mpr ht),sub_zero]
    exact (abs_eq_zero.mpr (h₅ t ht)).trans_le (exp_pos _).le
  filter_upwards [e.diagonal hw hJ hs i hi,e.matched.current hr z i hi] with s h₁ h₂ x t
  rw [masked]
  rcases le_or_gt (F.size t) (Meet.Weight.threshold w J s) with ht|ht
  · rw [ite_eq_left ht,h₁ x t ht,sub_self,abs_zero]
    exact (exp_pos _).le
  rw [ite_eq_right (not_le.mpr ht),Coupling.Observed.raw,h₂,ite_eq_right (not_le.mpr ht),
    sub_self,abs_zero]
  exact (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
