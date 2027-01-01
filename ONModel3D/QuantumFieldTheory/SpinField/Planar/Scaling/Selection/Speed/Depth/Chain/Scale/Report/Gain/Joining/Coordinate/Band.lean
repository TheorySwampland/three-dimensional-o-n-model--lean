module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Comparison
import Mathlib.Tactic.Positivity

/-! Restrict exactly once to indices with an invertible panel response.
The same restriction works for every seed and every iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Contact (Words Follows)
open Spectrum (Base Admitted)
open Joining.Lifting (Frame)
open scoped Classical Topology Ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N k a : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C H c d e : ℝ}
    {I : Type} {l : Filter I} {p : I → Letters A} {y : ∀ i, Base β L (p i)}
    {M : ℕ → Hilbert q →ₗ[ℝ] F} {R : ∀ i, ℕ → Hilbert (p i) →ₗ[ℝ] F}

open Carrier.Tier (Slim)
open Carrier.Balance (FixedOn NormLE slim_lower)
open Real (exp log)

open Joining.Lifting.Change (Chart Rate)

variable [Nonempty A] [FiniteDimensional ℝ F]
    {w : Panel β F N} {D : F ≃ₗ[ℝ] F}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {J : F ≃ₗ[ℝ] G}
    {B κ c₀ C₀ : ℝ}

local notation "f₀" => w.frame x (M N) D
local notation "f₁" => fun i => w.frame (y i) (R i N) D

omit [Nonempty A] [FiniteDimensional ℝ F] in
theorem Varies.restrict (hv : Varies l M R) {S : Set I}
    (hb : Set.range (Subtype.val : S → I) ∈ l) :
    Varies (p := p ∘ (Subtype.val : S → I)) (comap (Subtype.val : S → I) l)
      M (fun i => R i.val) := by
  intro n g f hg
  let G : I → Word A n → ℝ := fun i => if h : i ∈ S then g ⟨i,h⟩ else f
  have he (i : S) : G i.val = g i := dite_eq_left i.property
  have ht : Tendsto G l (𝓝 f) := by
    apply (tendsto_comap'_iff hb).mp
    simpa only [Function.comp_def,he] using hg
  refine ((hv n G f ht).comp (tendsto_comap (f := (Subtype.val : S → I)))).congr fun i => ?_
  simp only [Function.comp_apply,he]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem Center.band [l.NeBot] (h : Center x M w D J B)
    (hp : Words l p q) (hv : Varies l M R)
    (hκ : 0 < κ) (hl : ∀ᶠ i in l, Lower (p i) κ)
    (hk : 2 ≤ k) (hC : 0 < C) (hd : 0 < d)
    (h₀ : LocalBound x M k a d C) (h₁ : ∀ᶠ i in l, LocalBound (y i) (R i) k a d C)
    (hc : 0 < c₀) (hg : ∀ᶠ i in l, GrowthBound (y i) c₀ C₀) :
    ∃ r > (0:ℝ), ∃ T > (0:ℝ), ∀ᶠ i in l, ∀ b : Base β L (p i),
      Nonempty (Spectrum.Band b k (a+a) r T) := by
  obtain ⟨hb,hu⟩ := hv.regular hp w x y h.seed
  let H := ‖(1 : F →L[ℝ] F)‖+1
  let S := {i : I | w.Right (y i) (R i N) H ∧ LocalBound (y i) (R i) k a d C ∧
    GrowthBound (y i) c₀ C₀ ∧ Lower (p i) κ}
  have hS : S ∈ l := hu.and (h₁.and (hg.and hl))
  let b : S → I := Subtype.val
  have hmem : Set.range b ∈ l := mem_of_superset hS (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  have := (inferInstance : l.NeBot).comap_of_range_mem hmem
  have ht : Tendsto b (comap b l) l := tendsto_comap
  have hw : Words (comap b l) (p ∘ b) q := fun U z => (hp U z).comp ht
  have hv' : Varies (p := p ∘ b) (comap b l) M (fun i => R (b i)) := hv.restrict hmem
  have hs := w.seed_limit x (M N) D y (fun i => R i N) (fun _ => D) hp hb h.seed
  have hs' (z : F) := Lifting.reindex ht (hs z)
  have hr := w.right_center x (M N) h.seed (le_add_of_nonneg_right zero_le_one)
  have hw' : (1:ℝ) ≤ width m := by exact_mod_cast (show 1 ≤ width m by unfold width; omega)
  have ha := shared (C₀ := C₀) (f := f₀) (g := fun i => f₁ (b i)) hw hw' hc
    (w.price_pos (show 0 ≤ H by unfold H; positivity)) (fun i => i.property.2.2.1)
    (fun i => w.supported (y (b i)) (R (b i) N) D i.property.1) hs'
  obtain ⟨r,hr',T,hT,hband⟩ := h.compare (y := fun i => y (b i)) hw hv'
    hκ (fun i => i.property.2.2.2) hk hC hd h₀ (fun i => i.property.2.1)
    hs' hr (fun i => i.property.1) ha
  exact Lifting.restrict hS (fun i => y i.val) ⟨r,hr',T,hT,hband.mono fun i hi => hi _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
