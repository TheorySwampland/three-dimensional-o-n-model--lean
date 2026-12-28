module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Jet
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Simultaneously extract all real word coefficients from the bounded detector expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}

def series (b : Basis ι ℝ X) (u : ℤ → Reference.Expansion σ A X)
    (s : σ) (j : ℤ) (x : Letter.Pattern A) : MvPowerSeries ι ℝ :=
  taylor (((u j) x.1 x.2 s).compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap)

def Limits (l : Filter σ) (b : Basis ι ℝ X) (u : ℤ → Reference.Expansion σ A X)
    (p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ) : Prop :=
  ∀ j x d, Tendsto (fun s => coeff d (series b u s j x)) l (𝓝 (coeff d (p j x)))

theorem bounded (b : Basis ι ℝ X) (h : ∀ j S x, BoundedCoeff l (u j S x))
    (j : ℤ) (x : Letter.Pattern A) (d : ι →₀ ℕ) :
    (fun s => coeff d (series b u s j x)) =O[l] fun _ => (1:ℝ) := by
  let q := u j x.1 x.2
  let v := fun w : Fin d.degree → ι => b.equivFunL.symm.toContinuousLinearMap ∘ letter w
  simp only [series,coeff_taylor _ (d := d) rfl]
  refine IsBigO.fun_sum (A := fun w s => q s d.degree (v w)) ?_
  intro w _
  obtain ⟨C,hC⟩ := (h j x.1 x.2 d.degree).bound
  apply IsBigO.of_bound (C * ∏ i, ‖v w i‖)
  filter_upwards [hC] with s hs
  rw [norm_one,mul_one] at hs ⊢
  exact ((q s d.degree).le_opNorm (v w)).trans
    (mul_le_mul_of_nonneg_right hs (Finset.prod_nonneg fun _ _ => norm_nonneg _))

private theorem limit_real {f : σ → ℝ} (h : f =O[l] fun _ => (1:ℝ))
    (U : Ultrafilter σ) (hu : ↑U ≤ l) : ∃ a, Tendsto f (U : Filter σ) (𝓝 a) := by
  obtain ⟨C,hC⟩ := h.bound
  have hb : Metric.closedBall (0:ℝ) C ∈ U.map f := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ s in (U : Filter σ), f s ∈ Metric.closedBall (0:ℝ) C
    filter_upwards [hC.filter_mono hu] with s hs
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_one,mul_one] using hs
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (U.map f) hb
  exact ⟨a,ha⟩

/-- All times, finite words and degrees use the same refining filter. -/
theorem extract (b : Basis ι ℝ X) (h : ∀ j S x, BoundedCoeff l (u j S x))
    (U : Ultrafilter σ) (hu : ↑U ≤ l) :
    ∃ p, Limits (U : Filter σ) b u p := by
  choose p hp using fun j x d => limit_real (bounded b h j x d) U hu
  exact ⟨p,hp⟩

theorem of_unique (h : ∀ j S x, BoundedCoeff l (u j S x))
    (he : ∀ (U : Ultrafilter σ), ↑U ≤ l → ∀ q, Limits (U : Filter σ) b u q → q = p) :
    Limits l b u p := by
  intro j x d
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hu => ?_
  obtain ⟨q,hq⟩ := extract b h U hu
  rw [← he U hu q hq]
  exact hq j x d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
