module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Resolve
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! The response of one posterior step to an insertion summed over the lattice.
It is the difference of the total insertions before and after the step, since
one block of centered insertions is again a centered insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Letter.Period (packetResponse packetResponse_embed packetCovariance_hasSum covarianceSeries
  covarianceSeries_term)
open Letter.Period.Neutral (posterior_unit)
open Smooth (Available)
open Meet.Reading.Orbit.Moment (size size_nonneg)
open Meet.Restart.Layer (unitTest)
open Pair (splitError raw raw_apply)
open Stress.Fixed.Construction.Mesh.Root (Block.index)

local notation "e₀" => (embed (unitTest v.estimates) : Test)

private theorem box_ancestor (m : ℕ) {u : Site} (hu : u ∈ box m) : Digit.Hole.ancestor m 1 u = 0 := by
  rw [Digit.Hole.ancestor_succ,Digit.Hole.ancestor_zero]
  apply Stress.Fixed.Construction.Mesh.Root.Block.mem_tile.mp
  rw [Stress.Fixed.Construction.Mesh.Root.Block.tile,Stress.Fixed.Construction.Mesh.Root.Block.center,
    smul_zero,add_zero,Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,sub_zero]
  exact mem_box_norm.mp hu

/-- Every site is a coarse site together with a position in its block. -/
def cells (m : ℕ) : Site × ↥(box m) ≃ Site where
  toFun p := width m • p.1+p.2.val
  invFun x := (Digit.Hole.ancestor m 1 x,⟨Digit.Hole.digit m 0 x,Digit.Hole.digit_mem m 0 x⟩)
  left_inv p := by
    have h : Digit.Hole.ancestor m 1 (width m • p.1+p.2.val) = p.1 := by
      have := Digit.Hole.ancestor_shift m 1 p.2.val p.1
      rwa [pow_one,add_comm,box_ancestor m p.2.property,zero_add] at this
    refine Prod.ext h (Subtype.ext ?_)
    change Digit.Hole.digit m 0 _ = _
    rw [Digit.Hole.digit_eq_sub,Digit.Hole.ancestor_zero,h,add_sub_cancel_left]
  right_inv x := by
    change width m • Digit.Hole.ancestor m 1 x+Digit.Hole.digit m 0 x = x
    rw [Digit.Hole.digit_eq_sub,Digit.Hole.ancestor_zero,add_sub_cancel]

theorem block_hasSum {G : Site → ℝ} (h : Summable G) :
    HasSum (fun y => ∑ u ∈ box m, G (width m • y+u)) (∑' u, G u) := by
  have h₁ : HasSum (fun p : Site × ↥(box m) => G (cells m p)) (∑' u, G u) :=
    (cells m).hasSum_iff.mpr h.hasSum
  refine (h₁.prod_fiberwise fun y => hasSum_fintype _).congr_fun fun y => ?_
  exact (sum_coe_sort (box m) fun u => G (width m • y+u)).symm

variable (w : Letter.Period.Neutral s)

/-- The transfer coefficients of one block of centered insertions. -/
def blockEntry (k i : Fin r) : MvPowerSeries (Fin r) ℝ := (1+w.increment) k i

private theorem split_unit (F : Test) (u : Site) : splitError s F e₀ u = 0 := by
  have hu : linear (S u) e₀ = e₀ := by
    rw [linear_embed]
    exact congrArg embed (Meet.Restart.Layer.shift_unit (hk := v.fixed) (hh := v.homogeneous) (e := v.estimates) u)
  have he (F : Test) : blend F e₀ = F := LocalTest.blend_unit F v.estimates
  rw [splitError,hu,posterior_unit,he,he,sub_self]

private theorem split_centered (F : Test) (i : Fin r) (u : Site) :
    splitError s F (w.centered i) u =
      splitError s F (linear (v.U.I v.fixed) (w.column i)) u := by
  let y : Test := linear (v.U.I v.fixed) (w.column i)
  have hc : w.centered i = y-reading s.dynamics.Q y • e₀ := rfl
  let T : Test →ₗ[R] Test := ((posterior s).comp (Pair.multiplySeries F) -
    (Pair.multiplySeries (posterior s F)).comp (posterior s)).comp (linear (S u))
  have hT (G : Test) : splitError s F G u = T G := rfl
  have h₀ : T e₀ = 0 := split_unit F u
  rw [hT,hT,hc,map_sub,map_smul,h₀]
  exact (congrArg (T y - ·) (smul_zero (reading s.dynamics.Q y))).trans (sub_zero _)

private theorem split_hasSum (i : Fin r) (L : Dual ℝ B) (x : Test) :
    HasSum (fun u => L (a.eval M (reading s.dynamics.Q (splitError s x (w.centered i) u))))
      (L (a.eval M (reading s.dynamics.Q (packetResponse s (w.column i) x)))) := by
  let z : Test := linear (v.U.I v.fixed) (w.column i)
  let J (u : Site) : Test →ₗ[R] R := (reading s.dynamics.Q).comp (Pair.defect s (w.centered i) u)
  have hJ (u : Site) (x : Test) : J u x = reading s.dynamics.Q (splitError s x (w.centered i) u) :=
    congrArg (reading s.dynamics.Q) (Pair.defect_apply s x (w.centered i) u)
  have h := extend_hasSum a M (J := J)
    (K := (reading s.dynamics.Q).comp (packetResponse s (w.column i))) ?_ L x
  · simpa only [hJ,LinearMap.comp_apply] using h
  intro L f
  simp only [hJ,split_centered,LinearMap.comp_apply,packetResponse_embed,Pair.split_one]
  refine read_hasSum a M (fun d => packetCovariance_hasSum s f z d) (fun d k p hp => ?_) L
  simp only [covarianceSeries_term]
  refine Summable.of_nonneg_of_le (fun _ => size_nonneg ..)
    (fun u => Band.Path.size_sum _ _ k hp) (summable_sum fun c _ => ?_)
  exact (Meet.Reading.Orbit.Insertion.Variation.absolute (h₀ := s.dynamics.initial) v.screen v.homogeneous
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches f _ _).1 k p hp

theorem centered_reading (i : Fin r) : a.eval M (reading s.dynamics.Q (w.centered i)) = 0 := by
  let y : Test := linear (v.U.I v.fixed) (w.column i)
  have hc : w.centered i = y-reading s.dynamics.Q y • e₀ := rfl
  rw [hc,map_sub,map_smul,s.dynamics.law.normalized,smul_eq_mul,mul_one,sub_self,map_zero]

/-- The total insertion of a centered neutral test next to a formal test. -/
def total (L : Dual ℝ B) (x y : Test) : ℝ := ∑' u, L (a.eval M (raw s u x y))

theorem centered_summable (h : Available s) (L : Dual ℝ B) (x : Test) (i : Fin r) :
    Summable fun u => L (a.eval M (raw s u x (w.centered i))) := by
  obtain ⟨V⟩ := h.2 3 le_rfl
  obtain ⟨_,_,_,_,_,hs⟩ := Response.summable a M V h.1 L
  exact (hs x _ (Smooth.centered_above a M w V i) (centered_reading a M w i)).1

theorem response_split (h : Available s) (L : Dual ℝ B) (x : Test) (i : Fin r) :
    L (a.eval M (reading s.dynamics.Q (packetResponse s (w.column i) x))) =
      total a M L x (w.centered i) - ∑ k, total a M
        (L.comp (LinearMap.mulLeft ℝ (a.eval M (blockEntry w k i))))
          (posterior s x) (w.centered k) := by
  have h₁ := centered_summable a M w h L x i
  have h₂ := split_hasSum a M w i L x
  let G (u : Site) := L (a.eval M (reading s.dynamics.Q
    (blend (posterior s x) (posterior s (linear (S u) (w.centered i))))))
  have hG (u : Site) : L (a.eval M (raw s u x (w.centered i))) -
      L (a.eval M (reading s.dynamics.Q (splitError s x (w.centered i) u))) = G u := by
    have hr : a.eval M (raw s u x (w.centered i)) = a.eval M (reading s.dynamics.Q
        (posterior s (blend x (linear (S u) (w.centered i))))) :=
      Letter.Period.packet_stationary_read s a M _
    rw [hr,splitError,map_sub,map_sub,map_sub,sub_sub_cancel]
  have h₃ : HasSum G (total a M L x (w.centered i) -
      L (a.eval M (reading s.dynamics.Q (packetResponse s (w.column i) x)))) :=
    (h₁.hasSum.sub h₂).congr_fun fun u => (hG u).symm
  have hblock (y : Site) : ∑ u ∈ box m, G (width m • y+u) =
      ∑ k, L (a.eval M (blockEntry w k i) * a.eval M (raw s y (posterior s x) (w.centered k))) := by
    let J : Test →ₗ[R] R := (reading s.dynamics.Q).comp
      ((Pair.multiplySeries (posterior s x)).comp (linear (S y)))
    have hj (z : Test) : J z = raw s y (posterior s x) z := rfl
    have hs (u : Site) : G (width m • y+u) =
        L (a.eval M (J (posterior s (linear (S u) (w.centered i))))) := by
      have : posterior s (linear (S (width m • y+u)) (w.centered i)) =
          linear (S y) (posterior s (linear (S u) (w.centered i))) := by
        rw [← Product.shift_add_apply]
        exact posterior_translate_series s y _
      change L (a.eval M (reading s.dynamics.Q (blend _ _))) = _
      rw [this]
      rfl
    simp only [hs,← map_sum]
    have hb : linear (Meet.Restart.Layer.block v.fixed v.homogeneous) (w.centered i) =
        ∑ u ∈ box m, linear (S u) (w.centered i) := by
      apply Series.ext
      intro d
      simp only [term_linear,Meet.Restart.Layer.block,LinearMap.sum_apply,map_sum]
    rw [← hb,w.centered_motion a M i J,map_add,map_add,map_sum,map_sum]
    simp only [blockEntry,map_smul,smul_eq_mul,map_mul,hj,Matrix.add_apply,map_add,add_mul,sum_add_distrib,map_sum]
    congr 1
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [Matrix.one_apply_eq,map_one,one_mul]
    · intro k _ hk
      rw [Matrix.one_apply_ne hk,map_zero,zero_mul,map_zero]
  have h₄ := block_hasSum (m := m) h₃.summable
  simp only [hblock] at h₄
  have h₅ := hasSum_sum (s := univ) fun k (_ : k ∈ univ) => (centered_summable a M w h
    (L.comp (LinearMap.mulLeft ℝ (a.eval M (blockEntry w k i)))) (posterior s x) k).hasSum
  have h₆ := h₃.tsum_eq.symm.trans (h₄.unique h₅)
  change _ = ∑ k, total a M (L.comp (LinearMap.mulLeft ℝ (a.eval M (blockEntry w k i))))
    (posterior s x) (w.centered k) at h₆
  rw [← h₆,sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
