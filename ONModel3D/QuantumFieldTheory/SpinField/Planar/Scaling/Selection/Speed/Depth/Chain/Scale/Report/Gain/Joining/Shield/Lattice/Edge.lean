module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every crossing edge whose parent is an eligible query has all
its grades accounted for. A held observation supplies the inactive
ones, and the final cut supplies the others. -/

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

open Raw (Draw Evidence)
open Layer.Sensor (board label)
open Layer (angles)
open History (Disclosure)
variable {H : Layer.Board L.region (L.letter B U)}
    {P : Station H (panel σ b₀ s (g.dossier d mask))}
    {M : Position P Z}
    {F : Evidence (L.State B U)} {p' : Space}
    {x' y' : Draw L.region (L.State B U)}

def Holds (g : Scene L ℓ N v R o σ) (mask : Issue L s.length → Prop) (b₀ : U → B)
    (Z : Zone (g.mesh mask).balls) (a : ℕ) (l : ℝ) (F : Evidence (L.State B U)) :=
  ∀ u : Query L s.length ℓ N v R o, L.level (source u.val) ≤ a → ¬ Z.use u →
    l < dist Z.z ((g.mesh mask).center u) + (g.mesh mask).side u →
      (Issue.one σ b₀ s u.val).Adds F

namespace Arena

variable (A : Arena g mask Z a)
include A

theorem crossed (hi : L.level i ≤ a)
    (hd : dist (point L ℓ N i) p' ≤ size m ℓ N (L.level i))
    (hc : ¬ (Inside Z hs (point L ℓ N i) ↔ Inside Z hs p')) :
    allowed L ℓ N v R o i := by
  apply A.query hi
  by_cases h : Inside Z hs (point L ℓ N i)
  · linarith only [h.1,A.wide hi,size_pos m ℓ N (L.level i)]
  have hp : Inside Z hs p' := by by_contra hp; exact hc (iff_of_false h hp)
  linarith only [hp.1,A.wide hi,hd,size_pos m ℓ N (L.level i),
    dist_triangle Z.z p' (point L ℓ N i),dist_comm p' (point L ℓ N i)]

theorem disclosure (hp : ∀ u, P.source u = source u.val)
    (h : g.Holds (s := s) mask b₀ Z a l F)
    (hx : ∀ p, dist Z.z p ≤ l → Inside Z hs p)
    (j : Issue L s.length) (hi : L.level (source j) ≤ a)
    (hd : dist (point L ℓ N (source j)) p' ≤ size m ℓ N (L.level (source j)))
    (hc : ¬ (Inside Z hs (point L ℓ N (source j)) ↔ Inside Z hs p'))
    (hf : F.same x' y') (hn : M.Nearby (source j) p' x' y') :
    (Issue.one σ b₀ s j).same x' y' := by
  let u : Query L s.length ℓ N v R o := ⟨j,A.crossed hi hd hc⟩
  by_cases hu : Z.use u
  · refine hn u hu (hp _) ?_
    apply le_trans _ (close g u (mask := mask))
    exact hd.trans (le_mul_of_one_le_left (size_pos ..).le
      (by linarith only [Nat.cast_nonneg (α := ℝ) R]))
  refine (h u hi hu ?_).same hf
  change l < dist Z.z (point L ℓ N (source j)) + size m ℓ N (L.level (source j))
  by_contra! he
  exact hc (iff_of_true (hx _ ((le_add_of_nonneg_right (size_pos ..).le).trans he))
    (hx _ ((dist_triangle _ (point L ℓ N (source j)) _).trans
      ((add_le_add le_rfl hd).trans he))))

theorem letter (hp : ∀ u, P.source u = source u.val)
    (h : g.Holds (s := s) mask b₀ Z a l F) (hs' : Disclosure (b₀ ∘ Prod.snd) s)
    (hx : ∀ p, dist Z.z p ≤ l → Inside Z hs p)
    (hi : L.level i ≤ a) (hj : j ∈ children L i)
    (hc : ¬ (Inside Z hs (point L ℓ N i) ↔ Inside Z hs (point L ℓ N j)))
    (hf : F.same x' y') (hn : M.Nearby i (point L ℓ N j) x' y') :
    (board σ b₀).label j x' y' := by
  rcases i with p|z
  · exact (notMem_empty _ hj).elim
  obtain ⟨d',_,rfl⟩ := mem_image.mp hj
  have he := below_near (ℓ := ℓ) (N := N) g.regular (Below.daughter z d')
  exact (Issue.recover (z := z) hs' (fun r =>
    A.disclosure hp h hx (.inr (z,r)) hi (he.le.trans (half_le_self (size_pos ..).le))
      hc hf hn)).letters _ hj

end Arena

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
