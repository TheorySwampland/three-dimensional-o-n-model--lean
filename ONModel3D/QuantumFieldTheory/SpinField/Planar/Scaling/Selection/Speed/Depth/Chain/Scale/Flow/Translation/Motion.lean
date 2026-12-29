module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Translation.Mesh
import Mathlib.Tactic.Ring

/-! At an exact lattice mesh, the displacement of a terminal site
contributes a directional derivative of its translated magnetic test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical MeasureTheory Observation StatisticalMechanics
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open LineDeriv (lineDerivOp lineDerivOp_left_add lineDerivOp_left_smul)

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m : ℕ}

def motionVelocity (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest)
    (c : Spacing) (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq t : ℝ) (i : Site)
    (σ : Ω) (j : Site) (a : A × Tag.Bits) : ℝ :=
  fderiv ℝ (fun y => (e.response b b freq y).mass a) (signal ν S p c ψ t σ j)
    (fun k => Seed.input ν S p c k (Seed.shifted j (lineDerivOp (embed i) ψ)) t σ)

def motion (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest) (c : Spacing)
    (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits)) (L n : ℕ) (i : Site)
    (σ : Ω) (a : A × Tag.Bits) : ℝ :=
  let t := Real.log (width L)
  (-((width m : ℝ)^n)) * drive K (entrance ν S p c ψ b e freq t σ)
    (motionVelocity ν S p c ψ b e freq t i σ) n 0 a

private theorem shifted_add (i j : Site) (f : RealTest) :
    Seed.shifted (i+j) f = Seed.shifted i (Seed.shifted j f) := by
  apply SchwartzMap.ext
  intro u
  simp only [Seed.shifted,SchwartzMap.compSubConstCLM_apply]
  change f (u - embed (i+j)) = f (u - embed i - embed j)
  rw [map_add,sub_add_eq_sub_sub]

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {c : Spacing} {b : Law A} {e : Tag.Gain} {freq : ℝ}

private theorem shifted_input_add_smul (j : Site) (k : Fin 2)
    (f g : RealTest) (q t : ℝ) (σ : Ω) :
    Seed.input ν S p c k (Seed.shifted j (q • f + g)) t σ =
      q * Seed.input ν S p c k (Seed.shifted j f) t σ +
        Seed.input ν S p c k (Seed.shifted j g) t σ := by
  simp only [Seed.input,Observation.sample,Seed.shifted,componentTest,map_add,map_smul,smul_eq_mul]
  ring

theorem drive_motion (hS : IsRawField S)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits)) (hK : ∀ i, K i = K 0)
    (L n : ℕ) (i : Site) (σ : Ω) (a : A × Tag.Bits) :
    let t := Real.log (width L)
    let P := entrance ν S p c ψ b e freq t
    let V := rate ν S p c ψ b e freq t
    let τ := StatisticalMechanics.shift (Block.center 0 (radius m L n) i) σ
    drive K (P σ) (V σ) n i a =
      drive K (P τ) (V τ) n 0 a + motion ν S p c ψ b e freq K L n i τ a := by
  intro t P V τ
  let u : Site := (width m)^n • i
  let q : ℝ := (width m : ℝ)^n
  have hcenter : Block.center 0 L u = Block.center 0 (radius m L n) i := by
    simp only [Block.center,zero_add,u,width_radius,← mul_nsmul]
    rw [Nat.mul_comm]
  have hread (j : Site) (k : Fin 2) (f : RealTest) :
      Seed.input ν S p c k (Seed.shifted (u+j) f) t σ =
        Seed.input ν S p c k (Seed.shifted j f) t τ := by
    rw [shifted_add]
    change Seed.input ν S p c k (Seed.shifted u (Seed.shifted j f)) (Real.log (width L)) σ = _
    rw [input_shifted_mesh hS,hcenter]
  have hemb (j : Site) : embed (u+j) = q • embed i + embed j := by
    dsimp only [u,q]
    rw [map_add,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow]
  have hsignal (j : Site) : signal ν S p c ψ t σ (u+j) = signal ν S p c ψ t τ j :=
    funext fun k => hread j k ψ
  have hp : (fun j => P σ (u+j)) = P τ :=
    funext fun j => congrArg (e.response b b freq) (hsignal j)
  have htangent (j : Site) :
      tangent ν S p c ψ t σ (u+j) = tangent ν S p c ψ t τ j -
        q • fun k => Seed.input ν S p c k (Seed.shifted j (lineDerivOp (embed i) ψ)) t τ := by
    funext k
    simp only [tangent,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,velocity_shifted,hread,hemb,
      lineDerivOp_left_add,lineDerivOp_left_smul,shifted_input_add_smul]
    ring
  have hv : (fun j => V σ (u+j)) = V τ + (-q) • motionVelocity ν S p c ψ b e freq t i τ := by
    funext j a
    simp only [V,rate,hsignal,htangent,map_sub,map_smul,Pi.add_apply,Pi.smul_apply,
      motionVelocity,smul_eq_mul,neg_mul]
    exact sub_eq_add_neg _ _
  have he := congrFun (drive_translate K hK (P σ) (V σ) n i 0) a
  rw [add_zero] at he
  rw [he]
  change drive K (fun j => P σ (u+j)) (fun j => V σ (u+j)) n 0 a = _
  rw [hp,hv,drive_add,drive_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
