module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Frequency
import Mathlib.Tactic.Module

/-! A single complex number determines the highest-frequency pair in a fixed field channel at the true magnetic energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {m i : Fin 2} {n : ℕ}
    {p : Point 2} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

open Frequency (TopPair)
open Equator.Rigid (normalizedKernel)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
variable {Q : FieldLaw 2} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "A" => Grade.action s.geometry.conformal s.geometry.bounded (Δ+k)

include h in
theorem zero_of_coefficient {u v : Grade.level G₀ Δ (Δ+k)} (he : TopPair A k u v)
    (hu : u.val ∈ channel G₀ Δ m) (hv : v.val ∈ channel G₀ Δ m)
    (hz : coefficient s.geometry.conformal m k u.val v.val = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨hu',hv'⟩ := silent _ _ he hu hv hz
  have hy : (A).X ((A).X v) = -((k:ℝ)^2) • v := by
    rw [he.right,map_neg,map_smul,he.left,smul_smul,sq,neg_smul]
  exact ⟨Grade.frequency s h k le_rfl hu' (he.square A),
    Grade.frequency s h k le_rfl hv' hy⟩

theorem coefficient_sub (m : Fin 2) (k : ℕ) (u v x y : Space G Δ) :
    coefficient hc m k (u-x) (v-y) =
      coefficient hc m k u v - coefficient hc m k x y := by
  have ht : test hc (u-x) (v-y) m = fun z => test hc u v m z - test hc x y m z := by
    funext z
    simp only [test,read,inner_sub_left,Complex.ofReal_sub]
    ring
  have h₀ : radius (0:Point 2) < 1 := by simp [radius]
  rw [coefficient,ht,jet_sub _ _ _ (test_smooth hc _ _ m h₀) (test_smooth hc _ _ m h₀)]
  rfl

theorem coefficient_scale (m : Fin 2) (k : ℕ) (u v : Space G Δ) (c : ℂ) :
    coefficient hc m k (c.re • u - c.im • v) (c.re • v + c.im • u) =
      c * coefficient hc m k u v := by
  have ht : test hc (c.re • u - c.im • v) (c.re • v + c.im • u) m =
      fun z => c * test hc u v m z := by
    funext z
    apply Complex.ext <;>
      simp [test,read,inner_sub_left,inner_add_left,real_inner_smul_left]
  rw [coefficient,ht,constant_mul _ _ _ _ (test_smooth hc _ _ m (by simp [radius]))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
