module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Finite

/-! The scalar rounded-grid limits reassemble in the actual finite
stationary quotient. Every linear reading agrees with this value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M

def kernel (P : Fin q → Label s) (x : Region q) : B :=
  let _ := Letter.Scalar.finite_ring a.drift M
  let b := Module.finBasis ℝ B
  ∑ j, Grid.limit (width m) (gridRead a M (b.coord j) P) [] x • b j

private theorem width_one_lt (v : Model Q Δ m A) : 1 < width m := by
  exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)

theorem kernel_tendsto (h : Available s) (P : Fin q → Label s) (L : Dual ℝ B)
    {x : Region q} (hx : x ∈ separated q) :
    Tendsto (fun n => gridRead a M L P n (Grid.snap (width m) n x)) atTop
      (𝓝 (L (kernel a M P x))) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let b := Module.finBasis ℝ B
  let F (n : ℕ) : B := Product.joint a M (batch P n) (sites (Grid.snap (width m) n x))
  have ht (j) : Tendsto (fun n => b.coord j (F n)) atTop
      (𝓝 (Grid.limit (width m) (gridRead a M (b.coord j) P) [] x)) := by
    have he := Grid.sample_tendsto (width_one_lt v) open_separated
      (h.estimates a M P (b.coord j)) [] hx
    simpa only [Grid.sample, Grid.normalized, Grid.strideDiff, List.length_nil, pow_zero,
      one_smul, gridRead, F] using he
  have he := tendsto_finsetSum univ fun j _ => (ht j).mul_const (L (b j))
  convert he using 1
  · funext n
    change L (F n) = ∑ j, b.coord j (F n) * L (b j)
    conv_lhs => rw [← b.sum_repr (F n)]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  · congr 1
    rw [kernel, map_sum]
    simp only [map_smul, smul_eq_mul, b]

theorem kernel_read (h : Available s) (P : Fin q → Label s) (L : Dual ℝ B)
    {x : Region q} (hx : x ∈ separated q) :
    L (kernel a M P x) = Grid.limit (width m) (gridRead a M L P) [] x := by
  apply tendsto_nhds_unique (kernel_tendsto a M h P L hx)
  have he := Grid.sample_tendsto (width_one_lt v) open_separated
    (h.estimates a M P L) [] hx
  simpa only [Grid.sample, Grid.normalized, Grid.strideDiff, List.length_nil, pow_zero,
    one_smul] using he

theorem kernel_gram (h : Available s) {he : Outer v} {z : Level s he 3}
    (p : Projection z) (w : Letter.Period.Neutral s) (i j : Fin r) {u : Site} (hu : u ≠ 0) :
    kernel a M (block p w i j) (Grid.point (width m) 0 (pairSite u)) =
      Pair.gram p a M w u i j := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub, sub_eq_zero]
  have ht := kernel_tendsto a M h (block p w i j) L (pairSite_separated (m := m) hu)
  have he (n : ℕ) :
      Grid.snap (width m) n (Grid.point (width m) 0 (pairSite u)) =
        (width m)^n • pairSite u := by
    rw [← Grid.point_dilate_add (width_pos m) 0 n (pairSite u)]
    simpa only [zero_add] using Grid.snap_point (width_pos m) n ((width m)^n • pairSite u)
  simp only [he] at ht
  exact tendsto_nhds_unique ht (neutral_gram_limit p a M w L i j hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
