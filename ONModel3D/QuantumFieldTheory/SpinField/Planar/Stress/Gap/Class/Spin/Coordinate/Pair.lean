module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Null

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

/-! A two-point derivative fixes the secant modulo a null source.
First test the remainder on an arbitrary tower vector. Then move a
reflection from the remainder to the other argument. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι : Type} {V : ι → PointSource n} {H : PointSource.Collection ι}
    {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {R : Readings P} {x y : E} {i : Fin 3} {U F : PointSource n}
    {m : ℕ} {l : Fin m → ι} {w : Config 2 m} {p : Point 2}

open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Shell (mirror mirror_nonneg)

namespace Coordinate

variable {a b : ℕ → Site} {v : Point 2}

theorem mixed_sum {A B C : Observable} (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hA : IsBoundedObservable A) (hB : IsBoundedObservable B) (hC : IsBoundedObservable C)
    (s t : Site) :
    mixed ν (A+B) C s t = mixed ν A C s t + mixed ν B C s t := by
  simp only [mixed, Pi.add_apply, add_mul]
  exact integral_add (((hA.translate _).mul (hC.translate _)).integrable ν)
    (((hB.translate _).mul (hC.translate _)).integrable ν)

theorem remainder (hd : R.Derivative i x y) (hu : Secant.Represents (P.source x) U i)
    (w : E) (hv : v ≠ 0)
    (hb : Tendsto (fun j => position (mesh (n j)) (b j)) atTop (𝓝 v)) :
    Tendsto (fun j => mixed ν ((U.add (P.source y)).X j) ((P.source w).X j) 0 (b j))
      atTop (𝓝 0) := by
  have h₁ := R.secant_limit hu w hv hb
  rw [hd _ hv w] at h₁
  have h₂ : Tendsto (fun j => mixed ν ((P.source y).X j) ((P.source w).X j) 0 (b j))
      atTop (𝓝 (R.pair v y w)) := R.origin y w hv hb
  have h := h₁.add h₂
  rw [neg_add_cancel] at h
  exact h.congr fun j =>
    (mixed_sum ν (U.bounded j) ((P.source y).bounded j) ((P.source w).bounded j) 0 (b j)).symm

theorem mixed_move (S : Symmetry P) (F : PointSource n) (w : E) (j : ℕ) (s t : Site) :
    mixed ν ((P.source w).X j) ((reflected F).X j) s t =
      mixed ν (F.X j) ((P.source (S.act (Motion.coord 2) w)).X j)
        0 (0 - (Motion.coord 2).index (t-s)) := by
  let g := Motion.coord 2
  have he : (fun σ => (reflected F).X j (σ ∘ g.index)) = F.X j := by
    funext σ
    change F.X j ((σ ∘ (Motion.coord 2).index) ∘ axisReflection 2 0) = F.X j σ
    rw [Motion.coord_index]
    apply congrArg (F.X j)
    funext a
    refine congrArg σ ?_
    funext i
    by_cases h : i = 2
    · subst i
      simp [axisReflection]
    simp [axisReflection,h]
  have hr := g.mixed_eq P.free ((P.source w).bounded j) ((reflected F).bounded j) (t-s)
  rw [he] at hr
  rw [mixed_origin P.free ((P.source w).bounded j) ((reflected F).bounded j),← hr,
    ← mixed_origin P.free (F.bounded j) ((P.source (S.act (Motion.coord 2) w)).bounded j)
      ((Motion.coord 2).index (t-s)) 0, S.value]
  exact integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _)

theorem reflected_remainder (S : Symmetry P) (hd : R.Derivative i x y)
    (hu : Secant.Represents (P.source x) U i) (w : E) (hv : v ≠ 0)
    (hb : Tendsto (fun j => position (mesh (n j)) (b j - a j)) atTop (𝓝 v)) :
    Tendsto (fun j => mixed ν ((P.source w).X j) ((reflected (U.add (P.source y))).X j)
      (a j) (b j)) atTop (𝓝 0) := by
  let g := Motion.coord 2
  have hn := neg_ne_zero.mpr ((map_ne_zero_iff _ g.loc.injective).mpr hv)
  have hh : Tendsto
      (fun j => position (mesh (n j)) (0 - g.index (b j-a j))) atTop (𝓝 (-g.loc v)) := by
    simp only [position_pair _ _ 0,position_origin,g.location]
    simp only [zero_sub]
    exact ((g.loc.continuous.tendsto v).comp hb).neg
  refine (remainder hd hu (S.act g w) hn hh).congr fun j => ?_
  exact (mixed_move S _ w j (a j) (b j)).symm

theorem pair_limit {κ : Type} {γ : ℕ → ℕ} {V : κ → PointSource γ}
    {L : PointSource.Collection κ} (hj : PointSource.Joint ν V L)
    (i k : κ) {t : Config 2 2} (ht : Function.Injective t)
    {w : ℕ → Fin 2 → Site}
    (hw : Tendsto (fun j => position (mesh (γ j)) ∘ w j) atTop (𝓝 t)) :
    Tendsto (fun j => mixed ν ((V i).X j) ((V k).X j) (w j 0) (w j 1))
      atTop (𝓝 (L 2 ![i,k] t)) := by
  refine (hj.tendsto ![i,k] ht hw).congr fun j => ?_
  simp only [PointSource.reading,Transfer.productWord,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,mixed]
  rfl

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
