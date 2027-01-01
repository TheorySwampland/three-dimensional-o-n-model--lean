module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screen.Extra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Obtain the common physical neighborhood for any requested
screening order, with the budget power fixed in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (driveTest)
open Moment.Trial (Tails Envelope schedule)
open Moment.Guard (Scope)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c y : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n j P k : ℕ}
variable {S₀ : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {O : Set (FieldLaw 2)} {Z W η : ℝ} {N : ℕ}


theorem screened (scene : Scene hν hS hp) (S : Shell ν B G) (hA : 1 ≤ A)
    (hα : 0 < α) (n : ℕ) : Screened scene S A α n := by
  obtain ⟨Y,hY,hy⟩ := Screen.conversion hA
  obtain ⟨H,hH,Q,hh⟩ := Screen.central S.small.1 n
  obtain ⟨P,hr⟩ := Inward.screen S.small.1 hα n
  refine ⟨Screen.power P Q,?_⟩
  intro j
  obtain ⟨k,hk⟩ := hr j
  obtain ⟨Z,hZ,O,ho,hf,N,ht⟩ := Shelter.result hν hS hp scene.primary
    (quiet_family hν hS hp scene.ready).2.1 (Chart.floor_pos hA) k
  obtain ⟨V,hV,hv⟩ := hk Z hZ
  have ha := Inward.amount_pos S
  have h₀ : 1 ≤ Screen.rate H V S := by unfold Screen.rate; linarith only [ha,hH,hV]
  refine ⟨O,ho,hf,Y*Screen.rate H V S,one_le_mul_of_one_le_of_one_le hY h₀,2*N,?_⟩
  intro F hF w M a q p D l m e E X K C β hN h hO
  subst ν
  exact Screen.extra hy hH hV hh rfl hN hO ht hv h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice
end
