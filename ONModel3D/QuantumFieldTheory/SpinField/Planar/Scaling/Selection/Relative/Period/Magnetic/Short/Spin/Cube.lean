module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Color

/-! The magnetic joint kernel transforms under the full cubic group and signed color permutations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {q : ℕ} {T : ℝ}

open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Recovery.Letter.Restart.Symmetry (Group3)
open Band (EnergyIndex energyReadings cut)
open Smooth (turn turnMatrix turn_entry)

variable (V : Spectrum s 3) (p : Seed v) {α e : ℝ}

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "I" => EnergyIndex v 3 e
local notation "D" => EnergyIndex v 3 Δ
local notation "K" => normalizedKernel Q

open Letter.Period (packetGreen packetGreenConstant packetGreen_poisson
  packet_stationary_read packetGreenConstant_read packet_posterior scalar_read_ext)
open Meet.Restart.Layer (unitTest)
open Pair (multiplySeries)
open Smooth (turn_shift turn_blend turn_posterior localProduct)


open Recovery.Letter.Restart.Symmetry (site point)

def Seed.Cubic : Prop :=
  ∀ (g : Group3) (i : Fin 2), v.U.onTest v.fixed g (p.test i) =
    g.2.sign i • p.test (g.2.perm i)

theorem rotate_cubic (hd : Δ ≤ 3) (hc : p.Cubic) (g : Group3) (k : Fin 2) :
    (rotate a M V Δ g).mulVec (vector a M V p k) =
      algebraMap ℝ B (g.2.sign k) • vector a M V p (g.2.perm k) := by
  rw [rotate_vector a M V p hd,hc,← p.signed g.2,← rotate_vector a M V p hd]
  exact rotate_signed a M V p hd g.2 k

theorem turn_cube (g : Group3) (f f' : Fin q → Test) (t : Fin q → B)
    (h : ∀ i, Scaled a M (t i) (turn v r g (f i)) (f' i)) (J : List (Fin q)) (w : Fin q → Site) :
    Scaled a M (J.map t).prod (turn v r g (groupedSeries s J f w)) (groupedSeries s J f' (v.U.site g ∘ w)) := by
  intro H
  induction J generalizing H with
  | nil =>
    change a.eval M (H (turn v r g (embed (unitTest v.estimates)))) =
      1 * a.eval M (H (embed (unitTest v.estimates)))
    rw [turn,linear_embed,v.U.onTest_unit v.estimates,one_mul]
  | cons i J ih =>
    let x := turn v r g (groupedSeries s J f w)
    let z := linear (S (v.U.site g (w i))) (f' i)
    have h₁ := h i ((H.comp (multiplySeries x)).comp (linear (S (v.U.site g (w i)))))
    have h₂ := ih (H.comp (multiplySeries z))
    simp only [LinearMap.comp_apply,Pair.multiplySeries_apply] at h₁ h₂
    rw [LocalTest.blend_comm x,LocalTest.blend_comm x] at h₁
    rw [Product.groupedSeries_cons,Product.groupedSeries_cons,turn_blend,turn_shift,Function.comp_apply,
      h₁,h₂,List.map_cons,List.prod_cons,mul_assoc]


theorem product_cube (g : Group3) (P P' : Fin q → Label s) (t : Fin q → B)
    (h : ∀ i n, Scaled a M (t i) (turn v r g ((P i).input n)) ((P' i).input n))
    (n : ℕ) (z : Mesh q) :
    Scaled a M (∏ i, t i) (turn v r g (localProduct s (batch P n) z))
      (localProduct s (batch P' n) (meshAction g z)) := by
  have ht := turn_cube a M g (batch P n) (batch P' n) t (fun i => h i n) (indices q) (sites z)
  rw [indices,List.map_ofFn,List.prod_ofFn] at ht
  have he : v.U.site g ∘ sites z = sites (meshAction g z) := by rw [v.sites]; rfl
  rw [he] at ht
  exact ht

theorem kernel_cube (h : Available s) (g : Group3)
    (P P' : Fin q → Label s) (t : Fin q → B)
    (ht : ∀ i n, Scaled a M (t i) (turn v r g ((P i).input n)) ((P' i).input n))
    {x : Cloud q} (hx : Function.Injective x) :
    kernel a M P (region x) = (∏ i, t i) * kernel a M P' (region (action g x)) := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have hs : region x ∈ separated q := hx
  have hy : region (action g x) ∈ separated q := (point g.1).injective.comp hx
  have hb : 1 < width m := by exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)
  refine tendsto_nhds_unique (Smooth.kernel_tendsto a M h P L hs)
    ((moving a M h P' (L.comp (LinearMap.mulLeft ℝ (∏ i, t i))) hy _
      (acted_tendsto g x hb)).congr fun n => ?_)
  have he := product_cube a M g P P' t ht n (snap m n x) (reading s.dynamics.Q)
  rw [turn_read a M g] at he
  exact congrArg L he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
