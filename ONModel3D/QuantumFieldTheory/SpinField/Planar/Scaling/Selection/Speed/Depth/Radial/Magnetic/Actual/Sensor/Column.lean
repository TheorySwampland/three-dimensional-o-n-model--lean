module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Pi

/-! Read each potential through clipped prediction of a detector
column. The finite response acts linearly on the entire low space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset MeasureTheory Reference
open Meet.Reading (positive Hilbert record project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (mixtureMoment)
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier (canon energy Decays layer_size)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def point {N : ℕ} (x : Word A N) (y : Word A N) : ℝ := if y = x then 1 else 0

def layers {p : Letters A} (hp : ∀ S x, 0 < entries p S x) :
    Hilbert p →ₗ[ℝ] ∀ r, Word A r → ℝ where
  toFun := canon hp
  map_add' x y := by
    funext r u
    rw [Pi.add_apply,Pi.add_apply,canon,canon,canon]
    have he : Chain.Scale.Report.Gain.Carrier.inner hp (x+y) r =
        Chain.Scale.Report.Gain.Carrier.inner hp x r + Chain.Scale.Report.Gain.Carrier.inner hp y r := by
      cases r <;> simp only [Chain.Scale.Report.Gain.Carrier.inner,map_add,add_zero]
    rw [he,add_sub_add_comm,map_add]
  map_smul' c x := by
    funext r u
    rw [RingHom.id_apply,Pi.smul_apply,Pi.smul_apply,canon,canon]
    have he : Chain.Scale.Report.Gain.Carrier.inner hp (c • x) r =
        c • Chain.Scale.Report.Gain.Carrier.inner hp x r := by
      cases r <;> simp only [Chain.Scale.Report.Gain.Carrier.inner,map_smul,smul_zero]
    rw [he,← smul_sub,map_smul]

def aggregate (n : ℕ) : (∀ r, Word A r → ℝ) →ₗ[ℝ] Word A n → ℝ where
  toFun w := energy w n
  map_add' x y := by
    funext u
    simp only [energy,Pi.add_apply,sum_add_distrib]
  map_smul' c x := by
    funext u
    simp only [energy,RingHom.id_apply,Pi.smul_apply,smul_sum]

variable {N s m : ℕ} {U : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (hs : N ≤ s)

def scalar (f : Word A N → ℝ) (j : ℕ) : (∀ r, Word A r → ℝ) →ₗ[ℝ] ℝ where
  toFun w := pairing hc (positive (hq j) hκ) s (clipped hc hκ hq hs f j)
    (aggregate (Tree.combine s m) w)
  map_add' x y := by rw [map_add,pairing,map_add,_root_.add_apply]; rfl
  map_smul' c x := by rw [map_smul,pairing,map_smul,_root_.smul_apply]; rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (hN : D.sites ⊆ box N)

def vector (j : ℕ) : (∀ r, Word A r → ℝ) →ₗ[ℝ] X :=
  ∑ x : Word A N, (scalar hc hκ hq hs (point x) j).smulRight (D.test (project hN x))

theorem vector_apply (j : ℕ) (w : ∀ r, Word A r → ℝ) :
    vector hc hκ hq hs D hN j w =
      ∑ x : Word A N, pairing hc (positive (hq j) hκ) s (clipped hc hκ hq hs (point x) j)
        (energy w (Tree.combine s m)) • D.test (project hN x) := by
  rw [vector,LinearMap.sum_apply]
  rfl

variable {I : Type} [Fintype I] (K T : ℕ) (L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j))

def row (j k : ℕ) : (I → ℝ) →L[ℝ] X :=
  if j < T then
    ((vector hc hκ (fun i => hq (K+i)) hs D hN j).comp
      ((layers (positive (hq (K+j)) hκ)).comp (L (K+j-1-k) (K+j)))).toContinuousLinearMap
  else 0

theorem row_apply {j : ℕ} (hj : j < T) (k : ℕ) (x : I → ℝ) :
    row hc hκ hq hs D hN K T L j k x =
      vector hc hκ (fun i => hq (K+i)) hs D hN j
        (canon (positive (hq (K+j)) hκ) (L (K+j-1-k) (K+j) x)) := by
  rw [row,ite_eq_left hj]
  rfl

theorem expand {p : Letters A} (hp : ∀ S x, 0 < entries p S x)
    (M : (I → ℝ) →ₗ[ℝ] Hilbert p) (u : I → ℝ) :
    canon hp (M u) = ∑ i, u i • canon hp (M (Pi.single i 1)) := by
  change (layers hp) (M u) = ∑ i, u i • (layers hp) (M (Pi.single i 1))
  have he : u = ∑ i, u i • Pi.single i (1:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he,map_sum,map_sum]
  simp only [map_smul]

theorem response_eq (hT : T ≤ K) (b : ℤ → I → ℝ) :
    response K (row hc hκ hq hs D hN K T L) b =
      ∑ j ∈ range T, vector hc hκ (fun i => hq (K+i)) hs D hN j
        (∑ i ∈ range (K+j), ∑ x, b ((i:ℤ)-K) x •
          canon (positive (hq (K+j)) hκ) (L i (K+j) (Pi.single x 1))) := by
  rw [response,← sum_subset (range_mono hT) (by
    intro j _ hj
    have ht : ¬j < T := fun h => hj (mem_range.mpr h)
    simp only [row,ite_eq_right ht,_root_.zero_apply,sum_const_zero])]
  refine sum_congr rfl fun j hj => ?_
  rw [add_comm j K,← sum_range_reflect (fun i => ∑ x, b ((i:ℤ)-K) x •
    canon (positive (hq (K+j)) hκ) (L i (K+j) (Pi.single x 1))),map_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [row_apply _ _ _ _ _ _ _ _ _ (mem_range.mp hj),expand,
    show ((K+j-1-k:ℕ):ℤ)-K = j-1-(k:ℤ) by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
