module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Visit

/-! An accepted interval pays the unmasked base and every translated subgap in the same currency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

open Magnetic.Word.Collar (Guard Guards Guarded charge)
open NonGaussian MeasureTheory Real Filter
open Magnetic.Word.Random (Paid)
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A] {q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C c : ℝ} {k B j M : ℕ}
local notation "R" => Meet.Terminal.rule hc

theorem paid (hg : Guard ν ε C c) (hv : Guards ν ε hc q 0)
    {p n : ℕ} (hp : p ≤ n) (h₀ : 17 ≤ n)
    (hn : n ≤ a.cost h) (hH : a.cost h ≤ N) {d : ℝ} (hd : charge C c p n ≤ d) :
    Paid R q hH p hn d := by
  have ht := hg hc q 0 p n _ _ hp hn hH (hv n h₀) R (fun _ _ => rfl)
  exact fun T hT g hg => (ht T hT g hg).trans (mul_le_mul_of_nonneg_left hd hT)

def Funded (hc : Meet.Mixing.Interior K) (q : Letters A)
    (a : Cell) (h k j M : ℕ) :=
  2 * Collar.small j ≤ Cross.gap k h * width m ∧
  ∀ {N} (hH : a.cost h ≤ N), Paid (Meet.Terminal.rule hc) q hH a.r
    (le_refl (a.cost h)) (Collar.base j ^ M) ∧
    ∀ i : Fin (k+1), Paid (Meet.Terminal.rule hc) q hH ((band a h).low i)
      (high i) (Collar.base j ^ M)

theorem funded (hg : Guard ν ε C c) (hC : 0 < C) (hc' : 0 < c) (k B M : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {q : Letters A}, Guards ν ε hc q 0 →
      ∀ (a : Cell) (h : ℕ), j^3 ≤ h → (a.cost h:ℝ) ≤ exp (B*(j:ℝ)) →
        Funded hc q a h k j M := by
  filter_upwards [Collar.cheap hC hc' M B,Collar.gaps k] with j he hi q hv a h hj ht
  obtain ⟨h₁,h₂,h₃⟩ := hi h hj
  have h₄ : Cross.gap k h ≤ h := Nat.div_le_self ..
  refine ⟨Collar.enough h₃,fun hH => ⟨paid hc hg hv (Nat.le_add_right ..)
    (h₁.trans (h₄.trans (Nat.le_add_left ..))) le_rfl hH
    (he _ _ ht (Nat.add_le_add_left (h₂.trans h₄) _)),?_⟩⟩
  intro i
  have hu : 17 ≤ (band a h).high i :=
    (h₁.trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)
  exact paid hc hg hv (ordered i) hu (high i) hH
    (he _ _ ((Nat.cast_le.mpr (high i)).trans ht) (by
      change a.r + Cross.low h i + j^2 ≤ a.r + (Cross.low h i + Cross.gap k h)
      rw [add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add_left h₂ _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
