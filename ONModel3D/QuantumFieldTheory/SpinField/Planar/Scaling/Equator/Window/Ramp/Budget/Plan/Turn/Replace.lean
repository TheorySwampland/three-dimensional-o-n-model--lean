module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Density
import Mathlib.Tactic.Linarith

/-! A common replacement for a true sample in the presence of an old
panel. Its error separates the failed checks, terminal survivors and
single-trial costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics
open Trial.Magnetic (old fresh localH old_fresh)
open NonGaussian (betaChi)
open scoped ENNReal

variable {ν μ : State} {R : ℕ} {N X κ : ℝ} (t : Grid ν R N)
    {S V J P : Finset Site} {D : Finset Label} {Y : Panel} {c : Site}

def magnetic (U : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) :=
  ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (cmi (localH μ X V) (old (truth P)) (old D)
    (fresh (t.complete U ω z))) ∂t.exits U ∂(t.law U).toMeasure

def Replaced (U : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) (Y : Panel) (W : Finset Site) (κ : ℝ) : Prop :=
  (∫⁻ ω, ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) (D ∪ Y.read) (truth (t.A U ω)))
    ∂(t.law U).toMeasure) ≤ t.magnetic U μ X V P (D ∪ Y.read) +
      ENNReal.ofReal (N^(-κ) * cmi (Shell.H μ X V) (truth P) D (truth W) + 1/N^4)

variable (g : Gap c R S) {e : ℕ → ℝ} {F : ℝ}

theorem replace_le (hμ : ResamplesWindow betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hp : Disjoint P (t.W g J)) (hy : Y.support ⊆ t.W g J)
    (he : ∀ i < t.f, 0 ≤ e i)
    (hc : ∀ ω : t.Ω (t.U g J), ∀ i < t.f, t.Local ω i (t.good ω i)
      (localH μ X V) (old (truth P)) (old (D ∪ Y.read)) (e i))
    (hf : (t.failure (t.U g J) (fun ω i => t.good ω i) + 343*N^(-epsilon t.α)) *
      cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) + t.spend (t.U g J) e ≤ F) :
    (∫⁻ ω, ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) (D ∪ Y.read)
      (truth (t.A (t.U g J) ω))) ∂(t.law (t.U g J)).toMeasure) ≤
      t.magnetic (t.U g J) μ X V P (D ∪ Y.read) + ENNReal.ofReal F := by
  have hs := Trial.Magnetic.submodular hμ X
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  have h := t.aggregate (G := fun ω i => t.good ω i) hs (Geometry.core_cover g J t.w) hj
    he (fun ω i _ => t.good_adapted ω i) hc (t.bounded g hμ hw hp hy)
  simp_rw [Trial.Magnetic.local_cmi_old] at h
  rw [add_assoc] at h
  have hb := h.trans (add_le_add le_rfl hf)
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ fun ω =>
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint
      (truth_disjoint (hp.mono_right (t.chosen g hw ω))))]
  refine (ENNReal.ofReal_le_ofReal hb).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (le_of_eq ?_) le_rfl))
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun ω => integral_nonneg fun z => hs.cmi_nonneg_of_disjoint (old_fresh ..))]
  exact lintegral_congr fun ω => ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun z => hs.cmi_nonneg_of_disjoint (old_fresh ..))

theorem replacement (hμ : ResamplesWindow betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hp : Disjoint P (t.W g J)) (hy : Y.support ⊆ t.W g J)
    (h : 1/N^4 ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) →
      ∃ e : ℕ → ℝ, (∀ i < t.f, 0 ≤ e i) ∧
        (∀ ω : t.Ω (t.U g J), ∀ i < t.f, t.Local ω i (t.good ω i)
          (localH μ X V) (old (truth P)) (old (D ∪ Y.read)) (e i)) ∧
        (t.failure (t.U g J) (fun ω i => t.good ω i) + 343*N^(-epsilon t.α)) *
          cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) + t.spend (t.U g J) e ≤
          N^(-κ) * cmi (Shell.H μ X V) (truth P) D (truth (t.W g J))) :
    t.Replaced (t.U g J) μ X V P D Y (t.W g J) κ := by
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  rcases le_total (1/N^4) (cmi (Shell.H μ X V) (truth P) D (truth (t.W g J))) with ht | ht
  · obtain ⟨e,he,hc,hf⟩ := h ht
    exact t.replace_le g hμ hw hp hy he hc (hf.trans (le_add_of_nonneg_right (by positivity)))
  unfold Replaced
  refine le_trans ?_ (le_add_self)
  have hn := t.size.base
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (ht.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity : 0 ≤ N^(-κ)) hj))))
  refine le_trans (lintegral_mono (g := fun _ =>
    ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)))) ?_)
      (le_of_eq (by rw [lintegral_const,measure_univ,mul_one]))
  intro ω
  apply ENNReal.ofReal_le_ofReal
  have hb := (private_bound (X := X) (D := D) hμ hp hy
    (Trial.Magnetic.inside_truth.mpr (t.chosen g hw ω))).2
  rwa [Trial.Magnetic.local_cmi_old] at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
