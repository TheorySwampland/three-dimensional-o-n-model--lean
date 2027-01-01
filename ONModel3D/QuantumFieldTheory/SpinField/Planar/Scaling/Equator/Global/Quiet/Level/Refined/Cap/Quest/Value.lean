module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cross.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Sides

/-! A magnetic row on the enclosing disk determines every smaller physical realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

open UniqueCFT.Modular (standard polar)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Cap.Row (self quarter)

variable {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {A : VonNeumannAlgebra H} {r : Cyclic A Ω} {r' : Cyclic A.commutant Ω}
    {F : H → ℝ} {w : H} {Z : ℕ → self A}

def Complete (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H) : Prop :=
  ∀ w : H, Cross.Fixed u v K w → ∀ x ∈ K, ⟪w,x⟫_ℂ = 0

def Value (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (K : Submodule ℂ H) (F : H → ℝ) (w : H) : Prop :=
  ∀ x a, Quarter.Pairs u v x a 1 → ‖x‖ = 1 → a ∈ K → ⟪w,a⟫_ℂ = (F x : ℂ)

variable [K.HasOrthogonalProjection]

omit [CompleteSpace H] in
theorem tested (ha : z ∈ K) (x : H) : ⟪K.starProjection x,z⟫_ℂ = ⟪x,z⟫_ℂ := by
  have he := Submodule.starProjection_inner_eq_zero x z ha
  rw [inner_sub_left] at he
  exact (sub_eq_zero.mp he).symm

omit [K.HasOrthogonalProjection] in
theorem Value.unique (h : Value u v K F w) (hc : Complete u v K)
    (hy : Value u v K F y) (hw : w ∈ K) (hy' : y ∈ K) : w = y := by
  have hf : Cross.Fixed u v K (w-y) := by
    intro x a hp hx ha
    rw [inner_sub_left,h x a hp hx ha,hy x a hp hx ha,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hc _ hf _ (K.sub_mem hw hy')))

theorem small (h : Signal.Represents r r' K F y Z) (hi : A ≤ B)
    (ha : Nest.Reduces r r' K) (hb : Nest.Reduces u v K) :
    Value u v K F (K.starProjection ((Nest.restrict hi r r' u v).adjoint y)) := by
  intro x z hp hx hz
  rw [tested hz,adjoint_inner_left]
  exact h.reads _ _ ((Nest.read hi r r' u v z).pairs hp) hx (Nest.sector hi ha hb hz)

theorem lift (h : Signal.Represents r r' K F y Z) (hi : A ≤ B)
    (ha : Nest.Reduces r r' K) (hb : Nest.Reduces u v K)
    (hc : Complete u v K) (hw : Value u v K F w) (hk : w ∈ K) :
    Tendsto (fun n => K.starProjection (Quarter.test u v (Z n).val (Real.pi/2))) atTop (𝓝 w) := by
  let L := (Nest.restrict hi r r' u v).adjoint
  have hm : K.starProjection (L y) = w :=
    (small h hi ha hb).unique hc hw (K.starProjection_apply_mem _) hk
  have he (n : ℕ) : L (Row.quarter r r' (Z n)) = Quarter.test u v (Z n).val (Real.pi/2) := by
    apply ext_inner_left ℂ
    intro a
    unfold L
    rw [adjoint_inner_right]
    exact (Nest.read hi r r' u v a _ (Z n).property.1).symm
  rw [← hm]
  exact ((K.starProjection.continuous.tendsto _).comp
    ((L.continuous.tendsto _).comp h.converges)).congr fun n => congrArg K.starProjection (he n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
