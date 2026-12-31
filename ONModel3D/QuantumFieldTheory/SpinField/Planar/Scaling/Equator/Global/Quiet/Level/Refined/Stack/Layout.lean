module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Thread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Definition

/-! The common charge bounds every stage after the two local rim prices have been paid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
open MeasureTheory Filter
open Latitude (widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Pencil (base top fee clip)

variable {G : Ground H} {a b d r B : ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {P Q Z : ℝ → Set ℂ} {f e : ℝ → ℝ≥0∞}
    {s u v K : ℝ} {κ κ' : ℝ → ℝ}

open Biarc (Frame)
local notation "N" => planeNet G.net

def Protected (M : Set ℂ → VonNeumannAlgebra H) (a s u v : ℝ) (X Z : Set ℂ) :=
  ∃ F E : Set ℂ, Disjoint F E ∧ ∃ g h : Frame,
    Buffer.Patch M a u X Z F g ∧ Buffer.Patch M a v X Z E h ∧
    Pencil.base a s \ closure X ⊆ g.disk (a^8) ∪ h.disk (a^8)

structure Layout (M : Set ℂ → VonNeumannAlgebra H) (x : H) (a s d : ℝ)
    (P Q Z : ℝ → Set ℂ) (f : ℝ → ℝ≥0∞) (κ κ' : ℝ → ℝ) : Prop where
  unit : ∀ r ∈ Local s, Rung M a s (P r) (Q r) (Z r)
  protected_rim : ∀ r ∈ Local s, Protected M a s (κ r) (κ' r) (P r) (Z r)
  bounded : ∀ r ∈ Local s, Bornology.IsBounded (Z r)
  next : ∀ r ∈ Local s, ∀ t ∈ Local s, r+d ≤ t →
    ceiling a s (P r) (Z r) ⊆ stock a s (P t)
  actual : ∀ r ∈ Local s, f r ≤ take M x (P r) (Q r) (Z r)

theorem Layout.thread (h : Layout N x a s d P Q Z f κ κ')
    (he : ∀ r ∈ widths, Buffer.Controls x N a (κ r) (κ' r) (e r)) :
    Thread G x a s d P Q Z f e := by
  refine ⟨h.unit,h.next,h.actual,?_⟩
  intro r hr
  obtain ⟨F,E,ha,g,k,h₁,h₂,h₃⟩ := h.protected_rim r hr
  have ht := h.unit r hr
  refine he r hr.1 _ _ _ ht.condition (ht.condition.union (Pencil.base_open _ _))
    ht.receiver (h.bounded r hr) subset_union_left ht.rim ?_ _ _ ha _ _ h₁ h₂ ?_
  · exact disjoint_union_left.mpr ⟨ht.apart,
      disjoint_left.mpr fun _ hz hw => (ht.right hw).2 (outer a s hz)⟩
  intro z hz
  exact h₃ ⟨hz.1.resolve_left (fun h => hz.2 (subset_closure h)),hz.2⟩

theorem errors (h : Buffer.Price x M a K B)
    (hk : Buffer.Ready K κ) (hk' : Buffer.Ready K κ') :
    ∃ e : ℝ → ℝ≥0∞, Bound (B*a^5) e ∧
      ∀ r ∈ widths, Buffer.Controls x M a (κ r) (κ' r) (e r) := by
  classical
  obtain ⟨e,⟨g,hg,h₁,h₂⟩,he⟩ := h _ _ hk hk'
  let y r := if Buffer.Controls x M a (κ r) (κ' r) (e r) then e r else ⊤
  refine ⟨y,⟨g,hg,h₁,?_⟩,?_⟩
  · filter_upwards [h₂,he] with r hr hv
    rwa [show y r = e r from ite_eq_left hv]
  intro r _
  unfold y
  split
  · assumption
  unfold Buffer.Controls
  intros
  exact le_top

theorem layout (v : Vacuum x) (w : Seamless N) (ha : 0 < a)
    {n : ℕ} {θ C l : ℝ} (h : Pencil.Shape n C l a θ) (ht : θ ∈ Latitude.belt)
    (hf : ∀ s ∈ widths, ∃ P Q Z, Layout N x a s d P Q Z f κ κ')
    (hp : Pencil.Priced G x a B) (hd : 0 ≤ d) (hb : 0 < B)
    (he : Buffer.Price x N a K b)
    (hk : Buffer.Ready K κ) (hk' : Buffer.Ready K κ') :
    Bound (8000000*d*B+b*a^5) f := by
  obtain ⟨e,hh,hv⟩ := errors he hk hk'
  refine thread v w ha h ht (e := e) ?_ hp hd hb hh
  intro s hs
  obtain ⟨P,Q,Z,hf⟩ := hf s hs
  exact ⟨P,Q,Z,hf.thread hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
