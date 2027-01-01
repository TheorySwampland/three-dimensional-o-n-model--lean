module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Realize

/-! The exact cell and added fine letters form one valid recorded step. -/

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

include hS in
set_option maxHeartbeats 1100000 in
theorem step (hq : Homogeneous q) (hz : P.z = width m • a.z)
    (hf : Sides m a h F G)
    (hh : ∀ i : Fin (k+1), Paid R q hH ((band a h).low i) (high i) δ)
    (hu : Latent.Consistent U) (he : Reads (entries q S) U s n) (hw : ∀ y, 0 < entries q S y)
    (hb : ∀ {J : Type} [Fintype J] (E₀ : Kernel (↥S → A) J),
      sparseCost E₀.mass U s n x k 4 ≤ H₀)
    (hl : LocalDensity q (order k) D r B Z T₀) (ha : Projects q (U n) s x (order k) D ε Z T₀)
    (hv : 0 < v) (hp : v*((k+1:ℝ)*(0+ε)) + 16*(H₀+price D k B)/v^2 ≤ δ^2)
    (hg : 2*r ≤ Cross.gap k h * width m)
    (hn : ((univ : Finset (Option ↥(box D))).card:ℝ) ≤ M) (hB : fee k B ≤ M) :
    Screen.Step univ (outcome q T) W₁ 0 k M δ := by
  have hj := joint hc hs hS P hH F G hq hz
  have hr : Screen.Room D k r P.z m (band a h) := ⟨P.inside,hg⟩
  exact Screen.realize (hj.prefix hu he hw k le_rfl)
    (nonneg hc hS P hH F G) (sheet hc hS P hH F G hq) hj.main.push hl ha
    (hj.initial he hb) hv hp hr (fun i => deleted hc hS P hH F G hz hf i (hh i)) hn hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
