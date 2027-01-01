module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Cut

/-! Every actual test gains a restricted outer comparison. Only the
visible mask and observations from the retained generations are
needed at the last exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)

variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L s.length ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer (Position Station)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}
    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L s.length ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

open Layer (Target Mask selectedPrefix)
open Frontier.Letter.Physical (extract)
open Raw (Evidence)
variable {h e : ℕ} {Q : Ports (L.State B U)}
    {E Y C : Type} {f : L.State B U → Y} {k₀ : Y → E} {f₀ : L.State B U → C}
    {τ : Target L b₀ s h (Trace.window v z) Q}
    {tag : Mask n}

variable {g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ}
    {u₀ w₀ : Query L s.length ℓ (h+1) v R (axis 1 z)}
    {D₀ : Frontier.Layout (Query L s.length ℓ (h+1) v R (axis 1 z))}

open Layer (rangeTo mem_rangeTo)
open Layer.Spot (Visit Schedule)

open Layer (Sewn Position)
open Layer.Spot (Restricted)
open Layer.Delete (Knows shrink)
open History (Disclosure)

variable {hs₀ : Sweep.State (Query L s.length ℓ (h+1) v R (axis 1 z))}

theorem signal (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (d : ℕ) (τ : Target L b₀ s h (Trace.window v z) Q)
    (u : Query L s.length ℓ (h+1) v R (axis 1 z)) :
    Knows (rangeTo L (h+1)) ((panel σ b₀ s (g₀.dossier d (marked τ.mask))).one u) := by
  intro x y he
  change (Issue.one σ b₀ s u.val).code x y
  have ht := u.property.1
  rcases u with ⟨p|⟨p,_|i⟩,hu⟩
  · rfl
  · exact (Layer.label_at (he _ (mem_rangeTo.mpr ht))).symm
  exact congrArg (History.grade s i)
    (Layer.parent_at (b := b₀) (z := p)
      (fun _ hh => he _ (mem_rangeTo.mpr (hh.descends.bound.trans ht)))).symm

theorem start_cover (hc : Disclosure (b₀ ∘ Prod.snd) s)
    (ht : Q.Test (Trace.window e z) (Trace.window v z) f f₀ k₀)
    (hi : ∀ p, dist (g₀.rim m₀ τ).z p ≤ e+2*span R (ranks s.length R) m₀ →
      Inside (g₀.rim m₀ τ) hs₀ p) :
    (g₀.startPos d m₀ τ).Cover hs₀ (.record (k₀ ∘ f)) := by
  let A := g₀.first m₀ τ
  let M := g₀.startPos d m₀ τ
  have hh := g₀.held τ ht m₀
  constructor
  · intro i j h₁ he x y hx hy
    exact A.cover_low (M := M) (fun _ => rfl) hh hc hi (fun _ hr => start_cell hr)
      (mem_rangeTo.mp h₁.1) h₁.2 he hx hy
  intro i j h₁ he x y hx hy
  exact A.cover_raw (M := M) (fun _ => rfl) hh hi (fun _ hr => start_cell hr)
    rfl h₁.2 he hx hy

def start (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ) (d m₀ : ℕ)
    (τ : Target L b₀ s h (Trace.window v z) Q) (h₀ : τ.Outer)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (he : e ≤ v)
    (ho : g₀.Order (marked τ.mask) D₀) :
    Restricted (g₀.dossier d (marked τ.mask)) σ b₀ (g₀.rim m₀ τ) D₀ v
      (e+2*span R (ranks s.length R) m₀) Q (Trace.window e z) (Trace.window v z)
      (rangeTo L (h+1)) where
  uses := g₀.retained d τ
  single := g₀.signal d τ
  complete u _ _ h j hj := h j (mem_rangeTo.mpr ((forest_level hj).trans u.property.1))
  position := g₀.startPos d m₀ τ
  cut _ _ _ hi := start_cut he hi
  arrived _ _ _ ht := by
    obtain ⟨h₁,h₂⟩ := τ.knows h₀ (windows he) ht
    exact ⟨h₁,h₂,g₀.arrive τ he m₀ d ho ht,fun _ _ _ hi => start_cover hc ht hi⟩

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
