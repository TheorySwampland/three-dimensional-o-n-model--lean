module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Zero

/-! Uniform total variation for a true moving shell, with arbitrary private readings inscribed on the two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


open MeasureTheory NonGaussian StatisticalMechanics WordJet
open Recovery.Layer.Band.Tree (power word pair word_measurable)
open Meet.Separation (remote measurable_remote)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Cross (extended_mix later)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {K : Reference.Channel (width m) A} {q : Letters A}
    (hi : Meet.Mixing.Interior K)
local notation "R" => power (Meet.Terminal.rule hi) t

open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (shell)
open Magnetic.Word.Probe (Reads)
open Meet.Erase (inputs)
open Magnetic.Word.Survey (ring)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {l : Filter ℕ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {I J : Type} [Fintype I] [Fintype J]
    {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    {F : (↥S → A) → I → ℝ} {G : (↥S → A) → J → ℝ}

omit [Nonempty A] in
theorem ready (hv : Guarded ν ε hi l T z) (B : ℕ) :
    ∀ᶠ s in l, ∀ j ≤ T s, ∀ t, t+1 ≤ B*j → Guards ν ε hi (z s (-(j:ℤ))) t := by
  filter_upwards [hv (B+1)] with s hs j hj t ht
  have h : j ≤ (B+1)*T s := hj.trans (Nat.le_mul_of_pos_left (T s) (Nat.succ_pos B))
  exact hs (-(j:ℤ)) (by simpa using h) t
    (ht.trans (Nat.mul_le_mul (Nat.le_succ B) hj))

set_option maxHeartbeats 950000 in
theorem independence (h : Guard ν ε C c) (hC : 0 < C) (hc : 0 < c)
    (hv : Guarded ν ε hi l T z) (hq : ∀ s i, Homogeneous (z s i))
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i) :
    Survey.Independence l T K U := by
  intro M B
  obtain ⟨D,hD⟩ := eventually_atTop.mp (strips hi h hC hc 0 M B)
  refine ⟨D,?_⟩
  filter_upwards [ready hi hv B] with s hs j hj t H u h₁ h₂ h₃ h₄ S hS a I J _ _ F G hfg
  obtain ⟨N,hN,P,hP⟩ := placed m h₂ h₃ h₄
  let b := K.rule (fun _ => Classical.arbitrary A)
  let f : Kernel (↥S → A) I := ⟨F,hfg.left.1,hfg.left.2⟩
  let g : Kernel (↥S → A) J := ⟨G,hfg.right.1,hfg.right.2⟩
  have hu' := hs j (mem_Icc.mp hj).2 t h₂
  have hh := (hD j (mem_Icc.mp hj).1 hu' h₁ h₃ hN b).2.1
  have hp := hS.trans (Critical.Cut.box_subset (inside B m j))
  rw [← base_pow]
  exact Latent.zero a f g (hu _ _ _) (Latent.measure hi a hp P hN b f g (hq _ _) hP hfg hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
