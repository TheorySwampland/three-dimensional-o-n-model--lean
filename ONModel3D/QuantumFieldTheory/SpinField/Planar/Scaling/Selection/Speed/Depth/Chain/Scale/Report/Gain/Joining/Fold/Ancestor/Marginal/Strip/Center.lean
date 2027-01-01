module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Panel


/-! Use the small centered potential only in the inner half. Both the original block response and its replacement have the prescribed homogeneous degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Node (sprout active charge)
open Update.Power (Form applyTo vary_form potential_form)
open StatisticalMechanics (move)

def halfway {N : ℕ} (s : ℕ) (u : Site) (f : Word A s → ℝ) (x : Word A N) :=
  if h : u ∈ box (N/2) ∧ StatisticalMechanics.move u (box s) ⊆ box N then f (crop h.2 x) else 0

theorem halfway_eq {N : ℕ} (hu : u ∈ box (N/2)) (h : StatisticalMechanics.move u (box s) ⊆ box N)
    (f : Word A s → ℝ) : (halfway (N := N) s u f) = f ∘ crop h := by
  funext x
  rw [halfway,dite_eq_left ⟨hu,h⟩]
  rfl

theorem halfway_zero {N : ℕ} (hu : u ∉ box (N/2)) (f : Word A s → ℝ) :
    halfway (N := N) s u f = 0 := by
  funext x
  rw [halfway,dite_eq_right (fun h => hu h.1)]
  rfl

def includeTest (A : Type) (s N : ℕ) (u : Site) :
    (Word A s → ℝ) →ₗ[ℝ] (Word A N → ℝ) where
  toFun := halfway s u
  map_add' _ _ := by
    funext x
    simp only [Pi.add_apply,halfway]
    split <;> simp
  map_smul' _ _ := by
    funext x
    simp only [Pi.smul_apply,halfway,RingHom.id_apply]
    split <;> simp

def test (A : Type) (m N : ℕ) (u : Site) :
    Layers A →ₗ[ℝ] (Word A (combine N m) → ℝ) where
  toFun := sprout m N u
  map_add' _ _ := by
    funext x
    simp only [sprout,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Node.tick
    split <;> simp [partialWord,sum_add_distrib]
  map_smul' _ _ := by
    funext x
    simp only [sprout,Pi.smul_apply,RingHom.id_apply,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold Node.tick
    split <;> simp [partialWord,mul_sum]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)

theorem charge_form (N d : ℕ) (u : Site) :
    Form (d+1) (charge hc hq N d u) :=
  ((vary_form hc hq N d).next (test A m N u) (applyTo A m N)).map
    (((d:ℝ)+1)⁻¹ • LinearMap.id)

def loss (N s d : ℕ) (u : Site) (H : Layers A) : Word A N → ℝ :=
  charge hc hq N d u H - includeTest A s N u (Update.potential hc hq s d H)

theorem scale (N s d : ℕ) (u : Site) (H : Layers A) (c : ℝ) :
    loss hc hq N s d u (c • H) = c^(d+1) • loss hc hq N s d u H := by
  have h := (potential_form hc hq s d).scale c H
  rw [loss,loss,h,(charge_form hc hq N d u).scale,map_smul,smul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip
end
