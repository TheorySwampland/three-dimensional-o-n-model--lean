module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Neutral.Matrix

/-! The energy-three neutral projection is a two-label reading on the
smooth lattice family. It uses the original Gram kernel at each depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap shiftMap_zero unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (w : Letter.Period.Neutral s)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "I" => EnergyIndex v 3
local notation "W" => Band.ofLow z
local notation "b" => (width m:ℝ)

def neutral (i : Fin r) : Label s :=
  ⟨3, 3, W, fun j => p.row j (w.centered i)⟩

def block (i j : Fin r) : Fin 2 → Label s :=
  ![neutral p w i, neutral p w j]

def pairSite (u : Site) : Mesh 2 :=
  fun i => if i.1 = 0 then 0 else u i.2

@[simp] theorem sites_pair_zero (u : Site) : sites (pairSite u) 0 = 0 := by
  funext k
  simp [sites, pairSite]

@[simp] theorem sites_pair_one (u : Site) : sites (pairSite u) 1 = u := by
  funext k
  simp [sites, pairSite]

theorem pairSite_separated {u : Site} (hu : u ≠ 0) :
    Grid.point (width m) 0 (pairSite u) ∈ separated 2 := by
  let y := Grid.point (width m) 0 (pairSite u)
  have hz (k : Fin 3) : positions y 0 k = 0 := by simp [y, positions, Grid.point, pairSite]
  have ho (k : Fin 3) : positions y 1 k = (u k:ℝ) := by simp [y, positions, Grid.point, pairSite]
  have hne : positions y 0 ≠ positions y 1 := by
    intro h
    apply hu
    funext k
    have hk := congrFun h k
    rw [hz, ho] at hk
    exact_mod_cast hk.symm
  change Function.Injective (positions y)
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne h).elim
  · exact (hne h.symm).elim
  · rfl

private theorem grid_block (L : Dual ℝ B) (i j : Fin r) (n k : ℕ) (u : Site) :
    gridRead a M L (block p w i j) n (k • pairSite u) =
      L (a.eval M (Pair.raw s (k • u) ((neutral p w i).input n) ((neutral p w j).input n))) := by
  have hI : Product.indices 2 = [0,1] := rfl
  have hu (F : Series (Fin r) (regular v.fixed)) : linear (shiftMap v.fixed v.homogeneous 0) F = F := by
    apply Series.ext
    intro c
    rw [term_linear, shiftMap_zero, one_apply_eq_self]
  have he (F : Series (Fin r) (regular v.fixed)) : blend F (embed (unitTest v.estimates)) = F :=
    blend_unit F v.estimates
  rw [gridRead, Product.joint, Product.observation, hI, Product.groupedSeries_cons,
    Product.groupedSeries_cons, sites_scale, Pair.raw_apply]
  simp only [sites_pair_zero, sites_pair_one, smul_zero, hu]
  rw [Product.groupedSeries, List.map_nil, Product.combine_nil, he]
  rfl

private def coefficient (n : ℕ) (i : Fin r) : I → R :=
  (Pair.correction z ^ n).mulVec (fun j => p.row j (w.centered i))

private theorem coefficient_eval (n : ℕ) (i : Fin r) (k : I) :
    a.eval M (coefficient p w n i k) =
      ((Pair.inverse z a M)^n * p.table a M w) k i := by
  have h : (a.eval M).toRingHom.mapMatrix (Pair.correction z ^ n) =
      (Pair.inverse z a M)^n := map_pow _ _ _
  rw [← h, coefficient, Matrix.mulVec, dotProduct, Matrix.mul_apply, map_sum]
  exact sum_congr rfl fun _ _ => map_mul _ _ _

theorem gridRead_neutral (L : Dual ℝ B) (i j : Fin r) (n : ℕ) (u : Site) :
    gridRead a M L (block p w i j) n ((width m)^n • pairSite u) =
      L (Pair.pull p a M w (Pair.atDepth z z a M u n) i j) := by
  rw [grid_block]
  apply congrArg L
  let u' := (width m)^n • u
  let X := (b^(3:ℝ))^n
  let J := Pair.inverse z a M ^ n
  let P := p.table a M w
  let H := Pair.matrix z z a M u'
  change a.eval M (Pair.raw s u' ((C X : R) • Band.Frame.synth W (coefficient p w n i))
      ((C X : R) • Band.Frame.synth W (coefficient p w n j))) = _
  rw [Neutral.reading_scaled, Neutral.reading_synth, Pair.atDepth, Neutral.normalization_power]
  simp only [coefficient_eval]
  rw [Pair.pull_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
  have hscale : X*X = (b^((3:ℝ)+3))^n := by
    dsimp only [X]
    rw [← mul_pow, ← Real.rpow_add (zero_lt_two.trans v.wide)]
  rw [hscale]
  congr 1
  have he : Pᵀ * (Jᵀ * H * J) * P = (J * P)ᵀ * H * (J * P) := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [Matrix.mul_apply]; rfl

theorem neutral_gram_limit (L : Dual ℝ B) (i j : Fin r) {u : Site} (hu : u ≠ 0) :
    Tendsto (fun n => gridRead a M L (block p w i j) n ((width m)^n • pairSite u))
      atTop (𝓝 (L (Pair.gram p a M w u i j))) :=
  (Pair.gram_limit p a M w hu i j L).congr
    (fun n => (gridRead_neutral p a M w L i j n u).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
