module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Trim

/-!
# The price of replacing all local tables by one common table

Each retained label has identical signal and velocity in the two
tables. Only the conditional law changes. Centering at a given
realization of the plan costs at most twice the uncentered error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample} {k : Label}
    {S : Finset Label}

theorem row_trim (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label)
    (S : Finset Label) (i : ↥S) :
    Trim (N.row W ν r ω k S i) (N.subrow W ν r ω k S i)
      (N.includeFocus ω S i) (100 * N.depth k.1) :=
  ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
    fun j => (N.row_coverage W ν r ω k S i j).mp⟩

theorem centered_difference {X Y : Observable}
    (hX : Integrable X ν.toMeasure) (hY : Integrable Y ν.toMeasure) :
    Integrable (Grid.centered ν Y - Grid.centered ν X) ν.toMeasure ∧
    (∫ σ, |(Grid.centered ν Y - Grid.centered ν X) σ| ∂ν.toMeasure) ≤
      2 * ∫ σ, |X σ - Y σ| ∂ν.toMeasure := by
  have hi : Integrable (Grid.centered ν Y - Grid.centered ν X) ν.toMeasure :=
    (hY.sub (integrable_const _)).sub (hX.sub (integrable_const _))
  let A := ∫ σ, X σ - Y σ ∂ν.toMeasure
  have he (σ) : |(Grid.centered ν Y - Grid.centered ν X) σ| ≤ |X σ - Y σ| + |A| := by
    rw [show (Grid.centered ν Y - Grid.centered ν X) σ = -(X σ - Y σ) + A by
      simp only [A,Pi.sub_apply,Grid.centered,integral_sub hX hY]
      ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  refine ⟨hi, (integral_mono hi.abs ((hX.sub hY).abs.add (integrable_const |A|)) he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hX.sub hY).abs (integrable_const |A|), integral_const, probReal_univ,
    one_smul, two_mul]
  exact add_le_add le_rfl abs_integral_le_integral_abs

private theorem sum_center {I : Type} [Fintype I] {X Y : I → Observable}
    (hX : ∀ i, Integrable (X i) ν.toMeasure) (hY : ∀ i, Integrable (Y i) ν.toMeasure) :
    let Z := (∑ i, Grid.centered ν (Y i)) - ∑ i, Grid.centered ν (X i)
    Integrable Z ν.toMeasure ∧ (∫ σ, |Z σ| ∂ν.toMeasure) ≤
      2 * ∑ i, ∫ σ, |X i σ - Y i σ| ∂ν.toMeasure := by
  dsimp only
  rw [← Finset.sum_sub_distrib]
  let f (i : I) := Grid.centered ν (Y i) - Grid.centered ν (X i)
  have h (i : I) := centered_difference (hX i) (hY i)
  have hi : Integrable (∑ i, f i) ν.toMeasure := integrable_finsetSum' _ fun i _ => (h i).1
  have hi' (i : I) (_ : i ∈ Finset.univ) : Integrable (fun σ => |f i σ|) ν.toMeasure :=
    (h i).1.abs
  refine ⟨hi, (integral_mono hi.abs (integrable_finsetSum _ hi') ?_).trans ?_⟩
  · intro σ
    simp only [Finset.sum_apply]
    exact Finset.abs_sum_le_sum_abs _ _
  · rw [integral_finsetSum _ hi', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).2

def discrepancy (ν : Grid.Law) (p : Part) (r : ℕ) (ω : Sample) (k : Label)
    (S : Finset Label) (i : ↥S) : ℝ :=
  ∫ σ, |Grid.root ν (N.depth k.1) p (N.row W ν r ω k S i) σ -
    Grid.root ν (N.depth k.1) p (N.subrow W ν r ω k S i) σ| ∂ν.toMeasure

theorem local_full (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hs : S ⊆ N.larger.cut ω k) (j : ↥S) :
    let T := N.survey W ν r ω k S j
    let Z := N.localSum W ν p ω S -
      Grid.centered ν (Chain.fullRead T ν (N.depth k.1) p)
    Integrable Z ν.toMeasure ∧ (∫ σ, |Z σ| ∂ν.toMeasure) ≤
      2 * ∑ i : ↥S, N.discrepancy W ν p r ω k S i := by
  dsimp only
  rw [N.localSum_eq_rows W hν p hr ha hs,N.fullRead_eq W hν hc]
  have hb (i : ↥S) := N.row_integrable W hν hc p r ω k S i
  have hu (i : ↥S) := N.row_integrable W hν hc p r ω k (N.focus ω S i) (N.own ω S i)
  have he := sum_center (ν := ν)
    (X := fun i => Grid.root ν (N.depth k.1) p (N.row W ν r ω k S i))
    (Y := fun i => Grid.root ν (N.depth k.1) p (N.subrow W ν r ω k S i)) hb hu
  unfold discrepancy
  simp only [N.row_root] at he ⊢
  exact he

private theorem subtract_error {X Y Z D : Observable} {A B : ℝ}
    (h : Integrable (X - Y) ν.toMeasure ∧
      (∫ σ, |(X - Y) σ| ∂ν.toMeasure) ≤ 2 * A)
    (g : Integrable (Z - D) ν.toMeasure ∧
      (∫ σ, |(Z - D) σ| ∂ν.toMeasure) ≤ 2 * B) :
    (∫ σ, |(X - Z) σ - (Y - D) σ| ∂ν.toMeasure) ≤ 2 * (A + B) := by
  have he (σ) : (X - Z) σ - (Y - D) σ = ((X - Y) - (Z - D)) σ := by
    simp only [Pi.sub_apply]
    ring
  simp only [he]
  refine (integral_mono (h.1.sub g.1).abs (h.1.abs.add g.1.abs)
    (fun σ => abs_sub _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h.1.abs g.1.abs, mul_add]
  exact add_le_add h.2 g.2

theorem total_large_le (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) :
    let F := Chain.fullRead (N.largeTable W ν r ω k) ν (N.depth k.1) p
    let G := Chain.fullRead (N.patchTable W ν r ω k) ν (N.depth k.1) p
    (∫ σ, |total r (N.changes W ν p k.1 ω) σ -
      (Grid.centered ν F - Grid.centered ν G) σ| ∂ν.toMeasure) ≤
      2 * ((∑ i : ↥(insert k (N.patch ω k)),
              N.discrepancy W ν p r ω k (insert k (N.patch ω k)) i) +
        ∑ i : ↥(N.patch ω k), N.discrepancy W ν p r ω k (N.patch ω k) i) := by
  dsimp only
  rw [N.total_eq W ν p hr ha]
  exact subtract_error
    (N.local_full W hν hc p hr ha (N.patch_subset ω k) (N.insertEquiv ω k none))
    (N.local_full W hν hc p hr ha (S := N.patch ω k) (Finset.filter_subset _ _)
      ⟨_, (N.patch_nonempty ω k).choose_spec⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
