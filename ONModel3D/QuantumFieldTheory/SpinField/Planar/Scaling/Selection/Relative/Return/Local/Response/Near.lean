module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Transfer
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut
public import UniqueCFT.Analysis.Rigidity.Profile.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral

/-! The regulated insertion near one mark, together with the derivative of the
mark. One posterior step changes it only through the slow variation of the
cutoff and the splitting errors outside the cutoff. -/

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

open Letter.Period (partialTransfer partialTransfer_apply seriesPartial)
open Pair (splitError)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)

variable (w : Letter.Period.Neutral s) (L : Fin r → Dual ℝ (QuotientRing (Fin r) a.drift M))

/-- Weights for which one block of the weighted insertions reproduces them. -/
def Balanced : Prop := ∀ (k : Fin r) (x : B),
  ∑ i, L i (a.eval M (blockEntry w k i) * x) = L k x

def inserted (H : Test →ₗ[R] R) (x : Test) (y : Fin r → Test) (u : Site) : ℝ :=
  ∑ i, L i (a.eval M (H (blend x (linear (S u) (y i)))))

def markReading (H : Test →ₗ[R] R) (x : Test) : ℝ := ∑ i, L i (a.eval M (H (seriesPartial i x)))

def splitReading (H : Test →ₗ[R] R) (x : Test) (u : Site) : ℝ :=
  ∑ i, L i (a.eval M (H (splitError s x (w.centered i) u)))

def near (χ : Vector → ℝ) (k : ℕ) (H : Test →ₗ[R] R) (x : Test) : ℝ :=
  ∑' u : Site, χ (site (width m) k u) * inserted a M L H x w.centered u + markReading a M L H x

/-- One block step of a centered insertion around a given site. -/
def blockInput (u : Site) (i : Fin r) : Test := posterior s (linear (S u) (w.centered i))

theorem block_reading (J : Test →ₗ[R] R) (i : Fin r) :
    ∑ u ∈ box m, a.eval M (J (blockInput w u i)) =
      ∑ l, a.eval M (blockEntry w l i) * a.eval M (J (w.centered l)) := by
  have hb : linear (Meet.Restart.Layer.block v.fixed v.homogeneous) (w.centered i) =
      ∑ u ∈ box m, linear (S u) (w.centered i) := by
    apply Series.ext
    intro d
    simp only [term_linear,Meet.Restart.Layer.block,LinearMap.sum_apply,map_sum]
  simp only [blockInput,← map_sum]
  rw [← hb,w.centered_motion a M i J,map_add,map_add,map_sum,map_sum]
  simp only [blockEntry,map_smul,smul_eq_mul,map_mul,Matrix.add_apply,map_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [Matrix.one_apply_eq,map_one,one_mul]
  · intro l _ hl
    rw [Matrix.one_apply_ne hl,map_zero,zero_mul]

theorem site_norm (m k : ℕ) (u : Site) : ‖site (width m) k u‖ = ‖u‖/(width m:ℝ)^k := by
  have hb : 0 < (width m:ℝ)^k :=
    pow_pos (Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)) k
  have hs : site (width m) k u = ((width m:ℝ)^k)⁻¹ • fun j => (u j:ℝ) := by
    funext j
    simp only [site,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have hn : ‖fun j => (u j:ℝ)‖ = ‖u‖ := by
    rw [Pi.norm_def,Pi.norm_def]
    exact congrArg NNReal.toReal (Finset.sup_congr rfl fun j _ => NNReal.eq (Int.norm_cast_real _))
  rw [hs,norm_smul,norm_inv,Real.norm_of_nonneg hb.le,hn,div_eq_inv_mul]

theorem cutoff_outside {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) {m k : ℕ} {u : Site}
    (h : ρ*(width m:ℝ)^k < ‖u‖) : χ (site (width m) k u) = 0 := by
  refine hχ.zero _ ?_
  rw [site_norm,lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)) k)]
  exact h

variable {a M L}

theorem near_step (hL : Balanced a M w L) {ν : Collision.State} {S₀ : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S₀) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ p) (he : Letter.Packet.Field.Low.Outer v)
    {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) {H : Test →ₗ[R] R} (hH : Bounded a M H)
    (k : ℕ) (x : Test) :
    near a M w L χ (k+1) (H.comp (posterior s)) x - near a M w L χ k H (posterior s x) =
      ∑' y : Site, ∑ u ∈ box m, (χ (site (width m) (k+1) (width m • y+u)) - χ (site (width m) k y)) *
        inserted a M L H (posterior s x) (blockInput w u) y -
      ∑' u : Site, (1-χ (site (width m) (k+1) u)) * splitReading a M w L H x u := by
  let z := posterior s x
  let g (u : Site) := ∑ i, L i (a.eval M (H (blend z (blockInput w u i))))
  let e (u : Site) := splitReading a M w L H x u
  have hf (u : Site) : inserted a M L (H.comp (posterior s)) x w.centered u = g u + e u := by
    simp only [inserted,g,e,splitReading,← sum_add_distrib,← map_add]
    refine sum_congr rfl fun i _ => ?_
    rw [splitError]
    simp only [blockInput,z,LinearMap.comp_apply,add_sub_cancel]
  have hg (y u : Site) : g (width m • y+u) = inserted a M L H z (blockInput w u) y := by
    refine sum_congr rfl fun i _ => ?_
    have h : blockInput w (width m • y+u) i = linear (S y) (blockInput w u i) := by
      rw [blockInput,← Product.shift_add_apply]
      exact posterior_translate_series s y _
    rw [h]
  have hblock (y : Site) : ∑ u ∈ box m, inserted a M L H z (blockInput w u) y =
      inserted a M L H z w.centered y := by
    let J : Test →ₗ[R] R := H.comp ((Pair.multiplySeries z).comp (linear (S y)))
    have hj (q : Test) : H (blend z (linear (S y) q)) = J q := rfl
    simp only [inserted,hj]
    rw [sum_comm]
    have hs (i : Fin r) : ∑ u ∈ box m, L i (a.eval M (J (blockInput w u i))) =
        ∑ l, L i (a.eval M (blockEntry w l i) * a.eval M (J (w.centered l))) := by
      rw [← map_sum,block_reading,map_sum]
    simp only [hs]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => hL l _
  have hfin {n : ℕ} (f : Site → ℝ) : Summable fun u => χ (site (width m) n u) * f u := by
    obtain ⟨N,hN⟩ := exists_nat_gt (ρ*b^n)
    refine summable_of_ne_finset_zero (s := box N) fun u hu => ?_
    rw [cutoff_outside hχ (hN.trans (not_le.mp (mt mem_box_norm.mpr hu))),zero_mul]
  have hsplit : HasSum e (∑ i, L i (a.eval M (H (partialTransfer i (posterior s) x)))) :=
    hasSum_sum fun i _ => transfer_hasSum w hν hS hp hQ he hH i (L i) x
  have hmark : markReading a M L H z = markReading a M L (H.comp (posterior s)) x + ∑' u, e u := by
    rw [hsplit.tsum_eq,markReading,markReading,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [partialTransfer_apply,map_add,map_add,map_add,add_comm]
    rfl
  have h₁ : ∑' u : Site, χ (site (width m) (k+1) u) * g u = ∑' y : Site, ∑ u ∈ box m,
      χ (site (width m) (k+1) (width m • y+u)) * inserted a M L H z (blockInput w u) y := by
    rw [← (block_hasSum (m := m) (hfin (n := k+1) g)).tsum_eq]
    exact tsum_congr fun y => sum_congr rfl fun u _ => by rw [hg]
  have h₂ : ∑' y : Site, χ (site (width m) k y) * inserted a M L H z w.centered y =
      ∑' y : Site, ∑ u ∈ box m, χ (site (width m) k y) * inserted a M L H z (blockInput w u) y :=
    tsum_congr fun y => by rw [← mul_sum,hblock]
  have h₃ := (block_hasSum (m := m) (hfin (n := k+1) g)).summable
  have h₄ : Summable fun y : Site => ∑ u ∈ box m,
      χ (site (width m) k y) * inserted a M L H z (blockInput w u) y := by
    simpa only [← mul_sum] using hfin (n := k) fun y => ∑ u ∈ box m, inserted a M L H z (blockInput w u) y
  simp only [hg] at h₃
  rw [near,near,hmark,tsum_congr fun u => by rw [hf,mul_add],(hfin g).tsum_add (hfin e),h₁,h₂]
  have h₅ : ∑' u : Site, (1-χ (site (width m) (k+1) u)) * e u =
      ∑' u, e u - ∑' u : Site, χ (site (width m) (k+1) u) * e u := by
    rw [← hsplit.summable.tsum_sub (hfin e)]
    exact tsum_congr fun u => by ring
  have h₆ : ∑' y : Site, ∑ u ∈ box m, (χ (site (width m) (k+1) (width m • y+u)) -
      χ (site (width m) k y)) * inserted a M L H z (blockInput w u) y = _ :=
    (tsum_congr fun y => by simp only [sub_mul,sum_sub_distrib]).trans (h₃.tsum_sub h₄)
  rw [h₆,h₅]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
