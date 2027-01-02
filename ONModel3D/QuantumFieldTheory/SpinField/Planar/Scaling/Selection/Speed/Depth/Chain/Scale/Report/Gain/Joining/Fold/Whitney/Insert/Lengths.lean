module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Positivity

/-! Both lower visits use the same square insertion and the same outer marks, including the case where the earlier visit is one time step from the edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1200000

open Filter Asymptotics Finset Real
open Meet (PositiveScale depth lower_depth window)
open Meet.Weight (actual)
open Lag.Recenter (Span)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {g : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ}
    {s j : σ → ℕ} {S : ℕ → ℕ}

open Network
open Lag (marks)
variable {D : ℕ} {ι : Type} {i : σ → ℕ} (F : Flow.Frame ι)

theorem length_fit (ha : 2 ≤ D) (u v : ℝ) (y : ℕ)
    (hu : 0 ≤ u) (hy : (D:ℝ)*u ≤ y) (hz : (y:ℝ) ≤ ((D:ℝ)+1)*u)
    (h : v ≤ 2*u ∧ u ≤ 4*v) :
    v ≤ y ∧ (y:ℝ) ≤ (((D+1)*4:ℕ):ℝ)*v := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast ha
  refine ⟨h.1.trans ((mul_le_mul_of_nonneg_right hd hu).trans hy),hz.trans ?_⟩
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

theorem both (h : Span f g w D s j) (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hl : g ≤ atTop) (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hD : 2 ≤ D) (hj : j = depth w D ∘ s) :
    ∀ᶠ u in f, ∀ t ∈ ({s u-j u,s u-j u+1} : Finset ℕ),
      window w t ≤ 2*window w (s u) ∧ window w t ≤ (j u:ℝ) ∧
      (j u:ℝ) ≤ (((D+1)*4:ℕ):ℝ)*window w t := by
  have h' : Span f g w D s (fun u => j u-1) :=
    ⟨h.visit,h.bound.mono fun _ h => (Nat.sub_le ..).trans h⟩
  have hj₀ := (Read.depth_top hw (one_le_two.trans hD)).comp h.visit
  subst j
  filter_upwards [times h hw hJ hu hn,times h' hw hJ hu hn,h.before hw hJ hl,
    h.visit.eventually hw.large,h.visit.eventually (hw.upper_depth D),hj₀.eventually_ge_atTop 1]
    with u h₁ h₂ hs hv hz hy t ht
  have h₀ : window w t ≤ 2*window w (s u) ∧ window w (s u) ≤ 4*window w t := by
    rcases mem_insert.mp ht with rfl | h₀
    · exact h₁
    rw [mem_singleton.mp h₀]
    rw [show s u - (depth w D ∘ s) u + 1 = s u - ((depth w D ∘ s) u - 1) by omega]
    exact h₂
  exact ⟨h₀.1,length_fit hD _ _ _ (zero_le_one.trans hv) (lower_depth w D _) hz h₀⟩

theorem fitted_both (h : Span f g w D s j) (hw : PositiveScale g w)
    (hJ : Depth.Common g w J) (hl : g ≤ atTop)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hS : J ≤ fun t => (Actual.Integrability.cap S t:ℝ))
    (hD : 2 ≤ D) (hj : j = depth w D ∘ s)
    (hi : ∀ᶠ u in f, 4*i u ≤ j u) :
    ∃ B C, ∀ᶠ u in f, ∀ k, Fits w S B (s u-j u) (j u) (marks F (i u) (j u) k) ∧
      Fits w S C (s u-j u+1) (j u) (marks F (i u) (j u) k) := by
  have ht := h.earlier hw hJ
  have ht' := (Contact.shifted hw hJ le_rfl).comp ht
  have hv : Tendsto j f atTop := hj ▸ (Read.depth_top hw (one_le_two.trans hD)).comp h.visit
  have he := both h hw hJ hl hu hn hD hj
  obtain ⟨B,hB⟩ := fitted F hw hJ hS ht hv hi
    (he.mono fun _ h => (h _ (mem_insert_self ..)).2)
  obtain ⟨C,hC⟩ := fitted F hw hJ hS ht' hv hi
    (he.mono fun _ h => (h _ (mem_insert_of_mem (mem_singleton_self _))).2)
  refine ⟨B,C,?_⟩
  filter_upwards [hB,hC] with u h h' k
  exact ⟨h k,h' k⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
