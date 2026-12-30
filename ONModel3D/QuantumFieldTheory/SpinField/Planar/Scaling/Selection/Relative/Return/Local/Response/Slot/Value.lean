module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation

/-! The value of a separated product at grid points settles to the kernel. In one
slot the kernel is linear over the layer of the same energy. -/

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

open UniqueCFT.Rigidity.Arc (RealJet)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label columnLabel neutral insertionScale kernel gridRead Mesh sites Grid.point)

variable {a M} {q : ℕ}

/-- Integer positions of the marks as one point of the mesh. -/
def meshOf (y : Fin q → Site) : Mesh q := fun i => y i.1 i.2

theorem sites_meshOf (y : Fin q → Site) : sites (meshOf y) = y := rfl

theorem meshOf_separated {y : Fin q → Site} (hy : Function.Injective y) (t₀ : ℕ) :
    Grid.point (width m) t₀ (meshOf y) ∈ Smooth.separated q := by
  intro i j h
  refine hy (funext fun k => ?_)
  have hb : ((width m:ℝ)^t₀) ≠ 0 := (pow_pos (Nat.cast_pos.mpr
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)) _).ne'
  have hk : (y i k:ℝ)/(width m:ℝ)^t₀ = (y j k:ℝ)/(width m:ℝ)^t₀ := congrFun h k
  exact_mod_cast (div_left_inj₀ hb).mp hk

theorem grid_settles (h : Available s) (P : Fin q → Label s) {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ : ℕ) : Settles (fun k => Product.joint a M (Smooth.batch P (k+t₀))
      (fun i => (width m)^k • y i)) (kernel a M P (Grid.point (width m) t₀ (meshOf y))) := by
  intro L
  have hb := Smooth.base_one v
  let x := Grid.point (width m) t₀ (meshOf y)
  have hx : x ∈ Smooth.separated q := meshOf_separated hy t₀
  obtain ⟨C,hC,hr⟩ := Smooth.kernel_rapid a M h P L (K := {x}) isCompact_singleton
    (Set.singleton_subset_iff.mpr hx) one_pos
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have hp (k : ℕ) : Grid.point (width m) (k+t₀) ((width m)^k • meshOf y) = x := by
    rw [Nat.add_comm]
    exact Smooth.Grid.point_dilate_add hw t₀ k (meshOf y)
  have ht : Tendsto (fun k => C*(Smooth.Grid.mesh (width m) (k+t₀))^(1:ℝ)) atTop (𝓝 0) := by
    have h₁ := ((Smooth.Grid.tendsto_mesh (by exact_mod_cast hb : 1 < width m)).comp
      (tendsto_add_atTop_nat t₀)).const_mul C
    rw [mul_zero] at h₁
    refine h₁.congr fun k => ?_
    rw [Real.rpow_one]
    rfl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [(tendsto_add_atTop_nat t₀).eventually hr] with k hk
  have h₁ := hk ((width m)^k • meshOf y) (hp k)
  rw [hp,abs_sub_comm] at h₁
  exact h₁

theorem Settles.shift {E : Type*} [AddCommGroup E] [Module ℝ E] {f : ℕ → E} {x : E}
    (h : Settles f x) (d : ℕ) : Settles (fun k => f (k+d)) x :=
  fun ℓ => (h ℓ).comp (tendsto_add_atTop_nat d)

theorem slot_linear (P : Fin (q+1) → Label s) (l : Fin (q+1)) (N : ℕ) (Y : Fin (q+1) → Site)
    {I : Type*} [Fintype I] {A₀ : Label s} {A₁ : I → Label s} {c : I → B} {σ : B → R}
    (hσ : ∀ x, a.eval M (σ x) = x)
    (hA : Product.Agrees a M (A₀.input N) (∑ i, σ (c i) • (A₁ i).input N)) :
    Product.joint a M (Smooth.batch (Function.update P l A₀) N) Y =
      ∑ i, c i * Product.joint a M (Smooth.batch (Function.update P l (A₁ i)) N) Y := by
  have hu (A : Label s) : Smooth.batch (Function.update P l A) N =
      Function.update (Smooth.batch P N) l (A.input N) := by
    funext k
    by_cases hk : k = l
    · subst k
      simp only [Smooth.batch,Function.update_self]
    · simp only [Smooth.batch,Function.update_of_ne hk]
  simp only [hu,← slotMap_apply]
  refine (hA.scalar (slotMap P l N Y)).trans ?_
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,map_mul,hσ]

theorem kernel_slot (h : Available s) (P : Fin (q+1) → Label s) (l : Fin (q+1)) {T : ℝ}
    (V : Spectrum s T) (A₀ : Label s) (hA : A₀.energy ≤ T) {y : Fin (q+1) → Site}
    (hy : Function.Injective y) (t₀ : ℕ) :
    kernel a M (Function.update P l A₀) (Grid.point (width m) t₀ (meshOf y)) =
      ∑ i : Band.EnergyIndex v T A₀.energy, V.entry a M i (A₀.input 0) *
        kernel a M (Function.update P l (columnLabel V A₀.energy i)) (Grid.point (width m) t₀ (meshOf y)) := by
  refine Settles.unique (grid_settles h _ hy t₀) ?_
  have h₁ := Settles.sum (J := univ) fun i (_ : i ∈ univ) => (grid_settles (a := a) (M := M) h
    (Function.update P l (columnLabel V A₀.energy i)) hy t₀).linear
      (LinearMap.mulLeft ℝ (V.entry a M i (A₀.input 0)))
  refine fun ℓ => (h₁ ℓ).congr fun k => congrArg ℓ ?_
  exact (slot_linear P l (k+t₀) _ (σ := (Product.exists_section a M).choose)
    (Product.exists_section a M).choose_spec (Smooth.label_expand a M h V A₀ hA (k+t₀))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
