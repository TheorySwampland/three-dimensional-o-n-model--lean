module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Injective
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! For an inversion-odd highest pair the determining derivative is zero at every even order. -/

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

open Stress.WardFlux (magneticState magneticState_smooth)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Grade (level)
local notation "hn" => (by simp : Matrix.transpose (-1:Stress.Tensor) * (-1) = 1)

theorem negative (i : Fin 2) (hp : radius p < 1) :
    spatial G Δ (-1) (magneticState hc i p) = magneticState hc i (-p) := by
  refine extend (u := fun x => spatial G Δ (-1) (magneticState hc i x))
    (v := fun x => magneticState hc i (-x)) hp
    ((spatial G Δ (-1)).continuous.continuousAt.comp (magneticState_smooth hc i hp).continuousAt)
    ((magneticState_smooth hc i (by rwa [radius_neg])).continuousAt.comp continuousAt_id.neg) ?_
  intro q hn' hq
  rw [single_state hc i hn' hq,single_state hc i (neg_ne_zero.mpr hn')
    (by rwa [radius_neg]),spatial_state hc hn _ (single_good hn' hq)]
  have he : (-1:Stress.Tensor).mulVec ∘ ![q] = ![-q] := by
    funext j
    fin_cases j
    simp [Matrix.neg_mulVec,Matrix.one_mulVec]
  rw [he]

variable {Δ : ℝ} {Q : FieldLaw 2} (s : System Q Δ)
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "hc₀" => s.geometry.conformal

theorem odd_read {u : Space G₀ Δ} (hu : u ∈ Color.parity Q Δ (-1))
    (i : Fin 2) (hp : radius p < 1) :
    ⟪u,magneticState hc₀ i (-p)⟫ = -⟪u,magneticState hc₀ i p⟫ := by
  have h := spatial_inner hc₀ hn u (magneticState hc₀ i p)
  rw [Color.mem_parity.mp hu,negative hc₀ i hp,neg_one_smul,inner_neg_left] at h
  exact neg_eq_iff_eq_neg.mp h

theorem even_coefficient (hk : Even k) (m : Fin 2)
    {u v : Space G₀ Δ} (hu : u ∈ Color.parity Q Δ (-1)) (hv : v ∈ Color.parity Q Δ (-1)) :
    coefficient hc₀ m k u v = 0 := by
  let f := test hc₀ u v m
  let L := (-1:ℝ) • ContinuousLinearMap.id ℝ (Point 2)
  have hs : ContDiffAt ℝ ∞ f 0 := test_smooth hc₀ _ _ m (by simp [radius])
  have he : (fun z => f (L z)) =ᶠ[𝓝 0] fun z => (-1:ℂ) * f z := by
    filter_upwards [continuous_radius.continuousAt.eventually_lt_const
      (by simp [radius] : radius (0:Point 2) < 1)] with z hz
    simp only [L,_root_.smul_apply,ContinuousLinearMap.id_apply,neg_one_smul,
      f,test,read,odd_read s hu m hz,odd_read s hv m hz,Complex.ofReal_neg]
    ring
  have hm := (scale_change (axis (d:=2) 0) (-axis 1) (-1)).linear k
    (h := f) (x := 0) (by rw [map_zero]; exact hs)
  rw [map_zero,Complex.ofReal_neg,Complex.ofReal_one,hk.neg_one_pow,one_mul] at hm
  have hh := hm.symm.trans (((congr_jet _ _ _ he).eq_of_nhds).trans
    (constant_mul _ _ _ _ hs))
  rw [neg_one_mul] at hh
  change jet (axis 0) (-axis 1) k f 0 = 0
  linear_combination hh / 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
