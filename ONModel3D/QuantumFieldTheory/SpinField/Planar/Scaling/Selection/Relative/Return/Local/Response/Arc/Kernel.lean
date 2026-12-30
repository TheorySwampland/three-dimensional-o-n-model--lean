module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation
public import UniqueCFT.Analysis.Rigidity.Ward.Ascent

/-! Correlations of neutral labels along an arc, with one column of jets at every label.
They are linear in every column and smooth at separated positions. -/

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
open UniqueCFT.Rigidity (Ward.Kernel Ward.Slots Ward.Joint)
open UniqueCFT.Rigidity.Profile (separation)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated positions neutral kernel)
open scoped ContDiff

local instance (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

variable {N q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N)

/-- Neutral labels with columns of jets as coefficients. -/
def arcKernel (q : ℕ) : Ward.Kernel (Fin q) (Fin r → Jet ℂ N) (Jet ℂ N) := fun x c =>
  ∑ i : Fin q → Fin r, (∏ l, c l (i l))*(φ (kernel a M (fun l => neutral p w (i l)) x)).val

theorem arc_slots (x : Region q) : Ward.Slots (arcKernel a M p w φ q) x := by
  have hu (c : Fin q → Fin r → Jet ℂ N) (k : Fin q) (y : Fin r → Jet ℂ N) (i : Fin q → Fin r) :
      ∏ l, Function.update c k y l (i l) = y (i k)*∏ l ∈ univ \ {k}, c l (i l) := by
    rw [← prod_update_of_mem (mem_univ k)]
    refine prod_congr rfl fun l _ => ?_
    by_cases h : l = k
    · subst l
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
  constructor
  · intro c k y z
    simp only [arcKernel,hu,Pi.add_apply,add_mul,sum_add_distrib]
  · intro c k t y
    simp only [arcKernel,hu,Pi.smul_apply,smul_mul_assoc,smul_sum]

theorem linear_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Available s)
    (P : Fin q → Label s) (T : B →ₗ[ℝ] E) :
    ContDiffOn ℝ ∞ (fun x => T (kernel a M P x)) (separated q) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let e := finBasis ℝ B
  have he (x : Region q) : T (kernel a M P x) = ∑ j, e.coord j (kernel a M P x) • T (e j) := by
    conv_lhs => rw [← e.sum_repr (kernel a M P x),map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  simp only [he]
  exact ContDiffOn.sum fun j _ => (Smooth.kernel_smooth a M h P (e.coord j)).smul contDiffOn_const

theorem arc_smooth (h : Available s) (c : Fin q → Fin r → Jet ℂ N) :
    ContDiffOn ℝ ∞ (fun x => arcKernel a M p w φ q x c) (separated q) := by
  refine ContDiffOn.sum fun i _ => ?_
  exact linear_smooth a M h _ ((LinearMap.mulLeft ℝ (∏ l, c l (i l))).comp
    (Pair.jetRead a M φ).toLinearMap)

private theorem jet_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → Jet ℂ N} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun x => f x*g x) x := by
  let L : Jet ℂ N →L[ℝ] Jet ℂ N →L[ℝ] Jet ℂ N := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Jet ℂ N)))
  exact ((L.differentiableAt.comp x hf).clm_apply hg)

private theorem jet_prod {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : I → X → Jet ℂ N}
    {x : X} (J : Finset I) (hf : ∀ i ∈ J, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun x => ∏ i ∈ J, f i x) x := by
  induction J using Finset.induction_on with
  | empty => simp only [prod_empty]; exact differentiableAt_const _
  | insert i J hi ih =>
    simp only [prod_insert hi]
    exact jet_mul (hf i (mem_insert_self i J)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem arc_joint (h : Available s) {x : Region q} (hx : x ∈ separated q) :
    Ward.Joint (arcKernel a M p w φ q) x := by
  refine ⟨arc_slots a M p w φ x,fun c => ?_⟩
  refine DifferentiableAt.fun_sum fun i _ => jet_mul (jet_prod univ fun l _ => ?_) ?_
  · exact ((ContinuousLinearMap.proj («R» := ℝ) (i l)).comp
      (ContinuousLinearMap.proj («R» := ℝ) (φ := fun _ : Fin q => Fin r → Jet ℂ N) l)).differentiableAt.comp
        (x,c) differentiableAt_snd
  · have hd := ((linear_smooth a M h (fun l => neutral p w (i l))
      (Pair.jetRead a M φ).toLinearMap).differentiableOn (by simp)).differentiableAt
        (Smooth.open_separated.mem_nhds hx)
    exact DifferentiableAt.comp (g := fun y => Pair.jetRead a M φ
      (kernel a M (fun l => neutral p w (i l)) y)) (f := Prod.fst) (x,c) hd differentiableAt_fst

theorem region_injective {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (x : UniqueCFT.Rigidity.Profile.Config ι) : x ∈ (separation ι).region ↔
      Function.Injective (UniqueCFT.Rigidity.Profile.place x) := by
  constructor
  · intro h i j hij
    by_contra hn
    have h₁ := UniqueCFT.Rigidity.Profile.le_separation_iff.mp (le_refl ((separation ι).val x)) i j hn
    have h₂ : 0 < (separation ι).val x := h
    rw [hij,dist_self] at h₁
    exact h₂.not_ge h₁
  · intro h
    obtain ⟨i,j,hij,he⟩ := UniqueCFT.Rigidity.Profile.least_eq x
    change 0 < UniqueCFT.Rigidity.Profile.least x
    rw [he]
    exact dist_pos.mpr fun hn => hij (h hn)

theorem region_separated [Nontrivial (Fin q)] : (separation (Fin q)).region = separated q :=
  Set.ext fun x => region_injective x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
