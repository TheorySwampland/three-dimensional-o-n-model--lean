module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Kernel

/-! Mixed magnetic and neutral columns share a smooth kernel on the separated region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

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

open UniqueCFT.Rigidity.Profile (separation Config Vector place extend)
open UniqueCFT.Rigidity (Ward.Kernel Ward.Slots Ward.Joint Ward.RegularKernel Ward.extendSlots Ward.WardLaw
  Ward.Velocity Ward.drive Ward.slot)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated positions neutral kernel)
open scoped ContDiff


variable {N q : ℕ} (W : (Fin r ⊕ Fin 2) → Label s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N)

def labels {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s) (W : Fin 2 → Label s) : (Fin r ⊕ Fin 2) → Label s :=
  Sum.elim (Smooth.neutral p w) W

def mixed (q : ℕ) : Ward.Kernel (Fin q) ((Fin r ⊕ Fin 2) → Jet ℂ N) (Jet ℂ N) := fun x c =>
  ∑ i : Fin q → (Fin r ⊕ Fin 2), (∏ l, c l (i l))*(φ (Smooth.kernel a M (fun l => W (i l)) x)).val

theorem slots (x : Region q) : Ward.Slots (mixed a M W φ q) x := by
  have hu (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ N) (k : Fin q) (y : (Fin r ⊕ Fin 2) → Jet ℂ N) (i : Fin q → (Fin r ⊕ Fin 2)) :
      ∏ l, Function.update c k y l (i l) = y (i k)*∏ l ∈ univ \ {k}, c l (i l) := by
    rw [← prod_update_of_mem (mem_univ k)]
    refine prod_congr rfl fun l _ => ?_
    by_cases h : l = k
    · subst l
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
  constructor
  · intro c k y z
    simp only [mixed,hu,Pi.add_apply,add_mul,sum_add_distrib]
  · intro c k t y
    simp only [mixed,hu,Pi.smul_apply,smul_mul_assoc,smul_sum]

theorem smooth (h : Available s) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ N) :
    ContDiffOn ℝ ∞ (fun x => mixed a M W φ q x c) (separated q) := by
  refine ContDiffOn.sum fun i _ => ?_
  exact linear_smooth a M h _ ((LinearMap.mulLeft ℝ (∏ l, c l (i l))).comp
    (Pair.jetRead a M φ).toLinearMap)

theorem joint_at (h : Available s) {x : Region q} (hx : x ∈ separated q) :
    Ward.Joint (mixed a M W φ q) x := by
  refine ⟨slots a M W φ x,fun c => ?_⟩
  refine DifferentiableAt.fun_sum fun i _ => jet_mul (jet_prod univ fun l _ => ?_) ?_
  · exact ((ContinuousLinearMap.proj («R» := ℝ) (i l)).comp
      (ContinuousLinearMap.proj («R» := ℝ) (φ := fun _ : Fin q => (Fin r ⊕ Fin 2) → Jet ℂ N) l)).differentiableAt.comp
        (x,c) differentiableAt_snd
  · have hd := ((linear_smooth a M h (fun l => W (i l))
      (Pair.jetRead a M φ).toLinearMap).differentiableOn (by simp)).differentiableAt
        (Smooth.open_separated.mem_nhds hx)
    exact DifferentiableAt.comp (g := fun y => Pair.jetRead a M φ
      (Smooth.kernel a M (fun l => W (i l)) y)) (f := Prod.fst) (x,c) hd differentiableAt_fst

def extra (q : ℕ) : Ward.Kernel (Option (Fin q)) ((Fin r ⊕ Fin 2) → Jet ℂ N) (Jet ℂ N) :=
  relabel (finSuccEquiv q) (mixed a M W φ (q+1))

theorem inserted (x : Region q) (y : Vector) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ N) (u : (Fin r ⊕ Fin 2) → Jet ℂ N) :
    extra a M W φ q (extend x y) (Ward.extendSlots c u) =
      mixed a M W φ (q+1) (front y x) (Fin.cons u c) := by
  have h₁ : (fun j : Fin (q+1) × Fin 3 => extend x y (finSuccEquiv q j.1,j.2)) = front y x := by
    funext j
    obtain ⟨i,k⟩ := j
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simp only [finSuccEquiv_succ]
      rfl
  have h₂ : Ward.extendSlots c u ∘ finSuccEquiv q = Fin.cons u c := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    simp only [Function.comp_apply,finSuccEquiv_succ,Fin.cons_succ]
    rfl
  rw [extra,relabel,h₁,h₂]

theorem extra_slots (x : UniqueCFT.Rigidity.Profile.Config (Option (Fin q))) : Ward.Slots (extra a M W φ q) x :=
  relabel_slots _ (slots a M W φ _)

theorem regular_extra (h : Available s) [Nontrivial (Fin q)] : Ward.RegularKernel (extra a M W φ q) := by
  have : Nontrivial (Fin (q+1)) := (finSuccEquiv q).nontrivial
  refine relabel_smooth _ fun c => ?_
  rw [region_separated]
  exact (smooth a M W φ h c).of_le (by exact_mod_cast le_top)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
