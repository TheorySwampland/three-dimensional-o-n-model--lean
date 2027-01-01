module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Outlet
import Mathlib.Tactic.Linarith

/-! Above the stopping generation the only possible crossing edges are
at the known mothers and at the stopped ring. Both are paid for by
the fixed observation of the reference test. -/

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

open History (Disclosure)
open Layer.Sensor (board label)
open Layer.Spot (probes)
open Raw (Evidence Draw)
open Frontier.Letter.Physical (extract stopped common)
variable {x₀ y₁ : Draw L.region (L.State B U)}
    {hd : Jump m R (ranks s.length R) m₀ d}
    {hu : d ≤ L.level (source u.val)}

local notation "M" => g.mesh mask
local notation "Z₀" => g.renewed mask d u
local notation "P₀" => g.repeatPos mask b₀ hd u hu
local notation "i₀" => source u.val

open Raw.Exchange (patch)
open Layer (Board)
open Layer.Spot (Interior)
variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {E : Query L s.length ℓ N v R o → Raw.Weight L.region (L.State B U)}
local notation "V₀" => probes σ b₀ s (g.dossier d mask) E u

theorem crossed_high (hi : L.level i₀-d < L.level i)
    (hj : j ∈ children L i)
    (hc : ¬ (Inside Z₀ hs ((P₀).cell i) ↔ Inside Z₀ hs ((P₀).cell j)))
    (hx : ∀ p, dist (Z₀).z p ≤ 11*(M).width u/30 → Inside Z₀ hs p)
    (he : (V₀).fixed.same x₀ y₁) : (board σ b₀).label j x₀ y₁ := by
  obtain ⟨hk,hs'⟩ := Raw.Evidence.same_join.mp he
  rcases renew_edge hi hj hc with h|h
  · have ht := child_layer hj
    have hn : ¬ Inside Z₀ hs ((P₀).cell i) := renew_far (by omega)
    have hu' : Inside Z₀ hs ((P₀).cell j) := by
      by_contra hu'
      exact hc (iff_of_false hn hu')
    rw [renew_top h] at hu'
    have hh : dist (point L ℓ N i₀) (point L ℓ N j) < 19*(M).width u/30 := hu'.1
    have hr : dist (point L ℓ N i₀) (point L ℓ N j) < (M).width u + (M).side u := by
      linarith only [hh,(M).width_pos u,(M).positive u]
    have hd' : j ∈ group L i₀ R := by
      apply group_of_dist (ℓ := ℓ) (N := N) h
      rw [add_mul,one_mul]
      exact hr
    exact (g.dossier d mask u).sees σ b₀ hd' hk
  exact label.mpr (congrFun hs'.2 ⟨j,stop_cross hi hj h hc hx⟩).symm

theorem repeat_cover (hc : Disclosure (b₀ ∘ Prod.snd) s)
    (hx : ∀ p, dist (Z₀).z p ≤ 11*(M).width u/30 → Inside Z₀ hs p) :
    (P₀).Cover hs (V₀).fixed := by
  let A := g.reenter mask hd u hu
  have h : g.Holds (s := s) mask b₀ Z₀ (L.level i₀-d) (11*(M).width u/30) (V₀).fixed :=
    fun w h hn _ => (hn (show L.level (source w.val)+d ≤ L.level i₀ by omega)).elim
  constructor
  · intro i j hj hx' x y he hn
    rcases le_or_gt (L.level i) (L.level i₀-d) with hi|hi
    · exact A.cover_low («M» := P₀) (fun _ => rfl) h hc hx (fun _ hd => renew_low hd)
        hi hj hx' he hn
    exact crossed_high hi hj hx' hx he
  intro i j hj hx' x y he hn
  exact A.cover_raw («M» := P₀) (fun _ => rfl) h hx (fun _ hd => renew_low hd) rfl hj hx' he hn

theorem repeat_keep (ha : (g.dossier d mask u).Above (L.level i₀-d))
    (hx : ∀ p, dist (Z₀).z p ≤ 11*(M).width u/30 → Inside Z₀ hs p) (x y : Draw L.region (L.State B U))
    (he : (V₀).fixed.same x y) : (V₀).fixed.code x.2 (Raw.Exchange.patch ((P₀).atoms hs) x.2 y.2) := by
  obtain ⟨hk,hs'⟩ := Raw.Evidence.same_join.mp he
  refine ⟨top_code ha hk ?_,still_code (q := g.dossier d mask u) (x₀ := x) (y₁ := y) hs'.2⟩
  intro i j hi hj h
  rw [(P₀).cell_mem,(P₀).cell_mem] at h
  exact crossed_high hi hj h hx he

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
