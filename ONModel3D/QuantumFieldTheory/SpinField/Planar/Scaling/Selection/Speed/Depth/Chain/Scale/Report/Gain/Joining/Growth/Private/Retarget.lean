module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Cell

/-! The same ordered slots give a full private record and its coarse image.
The corrected kernel converges at each fixed position and depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {q : ℕ → Letters B} {hq : ∀ j S y, 0 < entries (q j) S y}
    {H : ℕ → Word B m → Law B} {s : List (Stage (Word B m × U))}
    {u : ∀ j, ℕ → (E₀ j).State → Site → U}

def frame (t : Carrier.Balance.Track B ρ J b G) (i : ℕ) (e : Experiment B m)
    (u : ℕ → e.State → Site → U) : Frame e B U m where
  input := e.read i
  atom := u i
  time := e.level i
  kernel z := History.retarget t (e.rules i z)
  initial := e.later i
  past := e.past i

/-- Every fixed collection of cells eventually occurs in full in the physical domain. -/
def Records (l : Filter ι) (E₀ : ι → Experiment B m) (t : Carrier.Balance.Track B ρ J b G)
    (u : ∀ j, ℕ → (E₀ j).State → Site → U) : Prop :=
  ∀ i N, ∀ᶠ j in l, ∃ c : ∀ z : ↥(box N), Cell t (E₀ j) i z.val,
    Function.Injective (fun z => (c z).index) ∧
      ∀ w (z : ↥(box N)), u j i w z.val = (c z).atom (w (c z).index)

theorem Records.prepare (h : Records l E₀ t u)
    (hs : ∀ i z w y, Tendsto (fun j => ((E₀ j).rules i z w).mass y) l (𝓝 ((H i w).mass y))) :
    Prepared l E₀ H := by
  refine ⟨fun i N => ?_,hs⟩
  filter_upwards [h i N] with j hj
  obtain ⟨c,hc,_⟩ := hj
  exact full_of_cells c hc

theorem Records.full (h : Records l E₀ t u) (i N : ℕ) :
    ∀ᶠ j in l, (frame t i (E₀ j) (u j)).Full N := by
  filter_upwards [h i N] with j hj
  obtain ⟨c,hc,he⟩ := hj
  refine ⟨⟨⟨_,hc⟩,fun z => (c z).level,fun z => (c z).atom,he,
    fun σ w z f => ((c z).distribution σ w).mean f,?_⟩⟩
  intro x y hxy
  funext z
  unfold Frame.localLaw
  rw [(frame t i (E₀ j) (u j)).past x y hxy]

theorem Records.aligned (h : Records l E₀ t u) (a : Prepared l E₀ H)
    (i : ℕ) (hp : ∀ N, Converges l E₀ (fun j => (E₀ j).view i N)
      (table (q i) (hq i) (box N))) :
    Aligned l (fun j => frame t i (E₀ j) (u j)) (hq i) (History.retarget t (H i)) := by
  refine ⟨h.full i,hp,?_⟩
  intro z w y
  exact ((a.tendsto i z w (b y)).div_const ((ρ.kernel w).mass (b y))).const_mul ((J w).mass y)

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
