module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import Mathlib.Tactic.Linarith

/-! A common replacement for a true sample in the presence of an old
panel, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics


variable {ν μ : State} {R : ℕ} {N X : ℝ} (t : Grid β ν R N) {V W P : Finset Site}
    {E : Finset Trial.Magnetic.Entry} {D : Finset Label} {Y : Panel}

theorem private_bound (hμ : ResamplesWindow β V μ) (hp : Disjoint P W)
    (hy : Y.support ⊆ W) (he : Trial.Magnetic.Inside W E) :
    cmi (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old (D ∪ Y.read)) E ∈
      Set.Icc 0 (cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  have hs := Trial.Magnetic.submodular hμ X
  have hd : Disjoint (Trial.Magnetic.old (truth P)) E := by
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact disjoint_left.mp hp hx (he _ hk (mem_singleton_self _))
  have hi : Trial.Magnetic.Inside W (Trial.Magnetic.old Y.read) :=
    Trial.Magnetic.inside_old.mpr (by rwa [sites_read])
  refine ⟨hs.cmi_nonneg_of_disjoint hd,?_⟩
  rw [Trial.Magnetic.old_union,← Trial.Magnetic.local_cmi_old]
  apply process hs (Trial.Magnetic.old_disjoint (truth_disjoint hp))
    (Trial.Magnetic.old_disjoint (truth_read ..))
  apply Trial.Magnetic.private_channels hμ
  intro i hi' x hx
  exact mem_toLeft.mpr (mem_toLeft.mpr (mem_union_right _
    (Trial.Magnetic.mem_old.mpr ((mem_truth _ _).mpr (hi.union he i hi' hx)))))

variable {J S : Finset Site} {c : Site} (g : Gap c R S)

theorem wall_subset {i : ℕ} (hw : 1/g.width ≤ N^t.β)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) (hi : i ≤ t.f) :
    t.wall (Geometry.location t.r ω b) i ⊆ t.W g J := by
  cases i with
  | zero =>
    intro y hy
    have hh := (Nat.le_mul_of_pos_right t.r t.size.side_pos).trans t.size.block_fits
    exact Geometry.support t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
      t.size.block_fits ω b (Bridge.in_cube.mpr
        ((Bridge.in_cube.mp hy).trans (Nat.cast_le.mpr hh)))
  | succ i =>
    rw [wall]
    exact sdiff_subset.trans (t.covers_parent g hw hi ω b)

theorem response_inside {i : ℕ} (hw : 1/g.width ≤ N^t.β)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) (hi : i ≤ t.f) (j : t.StopIndex) :
    Trial.Magnetic.Inside (t.W g J) (t.response ω b i j) := by
  rw [response]
  split
  · rename_i hx
    refine Trial.Magnetic.inside_fresh.mpr ?_
    intro q hq
    rw [mem_singleton.mp hq]
    exact t.covers_all g hw (hx.trans_le hi) ω b
  exact Trial.Magnetic.inside_truth.mpr (t.wall_subset g hw ω b hi)

theorem stage_inside {i : ℕ} (hw : 1/g.width ≤ N^t.β)
    (ω : t.Ω (t.U g J)) (hi : i ≤ t.f) (z : t.Stops (t.U g J)) :
    Trial.Magnetic.Inside (t.W g J) (t.stage ω i ∅ z) := by
  intro a ha
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
  rw [ite_eq_right (notMem_empty _)] at hb
  exact t.response_inside g hw ω b hi (z b) a hb

theorem bounded (hμ : ResamplesWindow β V μ)
    (hw : 1/g.width ≤ N^t.β) (hp : Disjoint P (t.W g J)) (hy : Y.support ⊆ t.W g J)
    (ω : t.Ω (t.U g J)) (i : ℕ) (hi : i ≤ t.f) (z : t.Stops (t.U g J)) :
    t.value ω (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old (D ∪ Y.read)) i z ∈
      Set.Icc 0 (cmi (Shell.H μ X V) (truth P) D (truth (t.W g J))) :=
  private_bound hμ hp hy (t.stage_inside g hw ω hi z)

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics

open scoped ENNReal

variable {ν μ : State} {R : ℕ} {N X κ : ℝ} (t : Grid β ν R N)
    {S V J P : Finset Site} {D : Finset Label} {Y : Panel} {c : Site}

def magnetic (U : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) :=
  ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (cmi (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old D)
    (Trial.Magnetic.fresh (t.complete U ω z))) ∂t.exits U ∂(t.law U).toMeasure

def Replaced (U : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) (Y : Panel) (W : Finset Site) (κ : ℝ) : Prop :=
  (∫⁻ ω, ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) (D ∪ Y.read) (truth (t.A U ω)))
    ∂(t.law U).toMeasure) ≤ t.magnetic U μ X V P (D ∪ Y.read) +
      ENNReal.ofReal (N^(-κ) * cmi (Shell.H μ X V) (truth P) D (truth W) + 1/N^4)

variable (g : Gap c R S) {e : ℕ → ℝ} {F : ℝ}

theorem replace_le (hμ : ResamplesWindow β V μ) (hw : 1/g.width ≤ N^t.β)
    (hp : Disjoint P (t.W g J)) (hy : Y.support ⊆ t.W g J)
    (he : ∀ i < t.f, 0 ≤ e i)
    (hc : ∀ ω : t.Ω (t.U g J), ∀ i < t.f, t.Local ω i (t.good ω i)
      (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old (D ∪ Y.read)) (e i))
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
    (ae_of_all _ fun ω => integral_nonneg fun z => hs.cmi_nonneg_of_disjoint (Trial.Magnetic.old_fresh ..))]
  exact lintegral_congr fun ω => ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun z => hs.cmi_nonneg_of_disjoint (Trial.Magnetic.old_fresh ..))

theorem replacement (hμ : ResamplesWindow β V μ) (hw : 1/g.width ≤ N^t.β)
    (hp : Disjoint P (t.W g J)) (hy : Y.support ⊆ t.W g J)
    (h : 1/N^4 ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) →
      ∃ e : ℕ → ℝ, (∀ i < t.f, 0 ≤ e i) ∧
        (∀ ω : t.Ω (t.U g J), ∀ i < t.f, t.Local ω i (t.good ω i)
          (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old (D ∪ Y.read)) (e i)) ∧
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
