module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Limit
public import UniqueCFT.Analysis.Rigidity.Ward.GridPart

/-! A functional of the regulated correlation is a sum of cut integrals, one for each
choice of labels. -/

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

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

local instance (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open UniqueCFT.Rigidity.Profile (Vector Cutoff exterior separation)
open UniqueCFT.Rigidity (Ward.approximation Ward.regulated Ward.logRadius Ward.GridValue Ward.FinitePart
  Ward.Removable Ward.average Ward.insert Ward.extendSlots)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region neutral kernel Grid.point)
open MeasureTheory (Integrable)

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

theorem front_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Available s)
    (P : Fin q → Label s) {y : Fin q → Site} (hy : Function.Injective y) (t₀ : ℕ) (j : Fin r)
    (T : B →ₗ[ℝ] E) {W : Vector → ℝ} (hW : Shielded W (Grid.point (width m) t₀ (meshOf y))) :
    Integrable fun x => W x • T (kernel a M (Fin.cons (neutral p w j) P)
      (front x (Grid.point (width m) t₀ (meshOf y)))) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let e := finBasis ℝ B
  let k (x : Vector) := kernel a M (Fin.cons (neutral p w j) P)
    (front x (Grid.point (width m) t₀ (meshOf y)))
  have hT (x : Vector) : W x • T (k x) = ∑ i, (W x*e.coord i (k x)) • T (e i) := by
    conv_lhs => rw [← e.sum_repr (k x),map_sum,smul_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_smul]; rfl
  change Integrable fun x => W x • T (k x)
  simp only [hT]
  exact MeasureTheory.integrable_finsetSum univ fun i _ =>
    (far_limit a M p w h P hy t₀ j (e.coord i) hW).1.smul_const _

/-- The part of a functional that reads one choice of labels. -/
def choice (ℓ : Dual ℝ (Jet ℂ n)) (c : Fin q → Fin r → Jet ℂ n) (i : Fin q → Fin r) : Dual ℝ (Jet ℂ n) :=
  ℓ.comp (LinearMap.mulLeft ℝ (∏ l, c l (i l)))

theorem regulated_choice (h : Available s) {χ : Vector → ℝ} {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ d : ℕ) (c : Fin q → Fin r → Jet ℂ n) (ℓ : Dual ℝ (Jet ℂ n))
    (hW : Shielded (exterior χ (Grid.point (width m) t₀ (meshOf y)) ((b⁻¹)^d))
      (Grid.point (width m) t₀ (meshOf y))) :
    ℓ (Ward.regulated χ ((b⁻¹)^d) (moreKernel a M p w (lower a M ψ) q) u
      (Grid.point (width m) t₀ (meshOf y)) c) =
      ∑ i : Fin q → Fin r, cutIntegral p (fun l => neutral p w (i l)) w ψ u χ
        (Grid.point (width m) t₀ (meshOf y)) (choice ℓ c i) d := by
  let x := Grid.point (width m) t₀ (meshOf y)
  let W := exterior χ x ((b⁻¹)^d)
  let k (j : Fin r) (i : Fin q → Fin r) (t : Vector) := kernel a M
    (Fin.cons (neutral p w j) fun l => neutral p w (i l)) (front t x)
  let T (j : Fin r) (i : Fin q → Fin r) : B →ₗ[ℝ] Jet ℂ n :=
    (LinearMap.mulLeft ℝ ((∏ l, c l (i l))*u j)).comp (Pair.jetRead a M (lower a M ψ)).toLinearMap
  have hk (t : Vector) : moreKernel a M p w (lower a M ψ) q (UniqueCFT.Rigidity.Profile.extend x t)
      (Ward.extendSlots c u) = ∑ i : Fin q → Fin r, ∑ j, T j i (k j i t) := by
    rw [more_extend,arcKernel,sum_comm,← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (q+1) => Fin r) _ _ fun i => ?_).symm
    obtain ⟨j,i⟩ := i
    rw [Fin.prod_univ_succ]
    have hl : (fun l => neutral p w (Fin.consEquiv (fun _ : Fin (q+1) => Fin r) (j,i) l)) =
        Fin.cons (neutral p w j) fun l => neutral p w (i l) := by
      funext l
      exact Fin.cases rfl (fun l => rfl) l
    rw [hl]
    change (∏ l, c l (i l))*u j*_ = u j*(∏ l, c l (i l))*_
    rw [mul_comm (u j)]
    rfl
  have hi (i : Fin q → Fin r) (j : Fin r) : Integrable fun t => W t • T j i (k j i t) :=
    front_integrable p h _ hy t₀ j (T j i) hW
  have hs (t : Vector) : W t • moreKernel a M p w (lower a M ψ) q (UniqueCFT.Rigidity.Profile.extend x t)
      (Ward.extendSlots c u) = ∑ i : Fin q → Fin r, ∑ j, W t • T j i (k j i t) := by
    rw [hk,smul_sum]
    exact sum_congr rfl fun i _ => smul_sum
  have hint : Integrable fun t => ∑ i : Fin q → Fin r, ∑ j, W t • T j i (k j i t) :=
    MeasureTheory.integrable_finsetSum univ fun i _ => MeasureTheory.integrable_finsetSum univ fun j _ => hi i j
  let ℓ' : Jet ℂ n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  have hcomm := ℓ'.integral_comp_comm hint
  change ℓ' (∫ t, W t • moreKernel a M p w (lower a M ψ) q (UniqueCFT.Rigidity.Profile.extend x t)
    (Ward.extendSlots c u)) = _
  simp only [hs]
  rw [← hcomm]
  have he (t : Vector) : ℓ' (∑ i : Fin q → Fin r, ∑ j, W t • T j i (k j i t)) =
      ∑ i : Fin q → Fin r, W t*∑ j, weigh a M (lower a M ψ) (choice ℓ c i) (u j) (k j i t) := by
    change ℓ _ = _
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul]
    refine congrArg (W t*·) (congrArg ℓ ?_)
    exact mul_assoc _ _ _
  simp only [he]
  refine MeasureTheory.integral_finsetSum univ fun i _ => ?_
  have hj (t : Vector) : W t*∑ j, weigh a M (lower a M ψ) (choice ℓ c i) (u j) (k j i t) =
      ∑ j, W t*weigh a M (lower a M ψ) (choice ℓ c i) (u j) (k j i t) := mul_sum ..
  simp only [hj]
  exact MeasureTheory.integrable_finsetSum univ fun j _ => (far_limit a M p w h _ hy t₀ j
    (weigh a M (lower a M ψ) (choice ℓ c i) (u j)) hW).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
