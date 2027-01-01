module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Step

/-! The unmasked one-step estimate uses the same moment interpolation and cutoff as the annular experiment. -/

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

variable (hS : S ⊆ box (2*D)) (P : Place D (a.cost h) N m) (hH : a.cost h ≤ N)
local notation "Ω" => Full A A m (a.cost h) N
local notation "R" => Meet.Terminal.rule hc

variable (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
local notation "Q" => Cross.actual R q.toMeasure hH
local notation "E" => Kernel.pair (near hS P F) (far hS P G)
local notation "W" => Kernel.law E Q
local notation "T" => triple (report hs) (F.along Prod.fst) G

open Magnetic.Word.Random (Paid)
open Magnetic.Word.Screen (Band Half)
variable {k : ℕ} {δ : ℝ}


open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Survey (privateLaw sparseCost LocalDensity Projects Sheet)
open Screen (order fee price)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {Z : Sheet D A → Direction} {T₀ : ↥(box D) → Sheet D A → Direction}
    {M H₀ B ε v : ℝ} {r : ℕ}
local notation "W₁" => stage (report hs) (F.along Prod.fst) G U s n x

open PowerSeries

include hS in
set_option maxHeartbeats 1200000 in
theorem bound (hq : Homogeneous q) (hz : P.z = width m • a.z)
    (hf : Sides m a h F G)
    (hh : ∀ i : Fin (k+1), Paid R q hH ((band a h).low i) (high i) δ)
    (hu : Latent.Consistent U) (he : Reads (entries q S) U s n) (hw : ∀ y, 0 < entries q S y)
    (hb : ∀ {J : Type} [Fintype J] (E₀ : Kernel (↥S → A) J),
      sparseCost E₀.mass U s n x k 4 ≤ H₀)
    (hl : LocalDensity q (order k) D r B Z T₀) (ha : Projects q (U n) s x (order k) D ε Z T₀)
    (hv : 0 < v) (hp : v*((k+1:ℝ)*(0+ε)) + 16*(H₀+price D k B)/v^2 ≤ δ^2)
    (hg : 2*r ≤ Cross.gap k h * width m)
    (hn : ((univ : Finset (Option ↥(box D))).card:ℝ) ≤ M) (hB : fee k B ≤ M)
    {p d A₀ : ℕ} {α β : ℝ} (hα : 0 < α) (ht : (2:ℝ)^(2*p+1)*α ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hδ : δ = β^2)
    (hk : (k+1:ℝ) ≤ M) (h₀ : 18 ≤ M) (h₁ : Real.exp 1 ≤ M)
    (h₂ : M^(13*k+9)*β ≤ α^(d+1+2*A₀))
    (h₃ : ∀ {J : Type} [Fintype J] (E₀ : Kernel (↥S → A) J),
      sparseCost E₀.mass U s n x k ((2*p+1)*2) ≤ (α^d)⁻¹) :
    ∑ y, outcome q T y * |coeff k ((W₁ y).defect 0)|^(p+1) ≤ α^A₀ := by
  have hj := joint hc hs hS P hH F G hq hz
  have hi := hj.initial he h₃
  have h₄ := step hc hs hS P hH F G hq hz hf hh hu he hw hb hl ha hv hp hg hn hB
  rw [hδ] at h₄
  exact hi.precise (fun y _ => Latent.outcome_nonneg ..) hα ht
    ((h₄.bound hβ hβ₁ hk h₀ h₁).trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
