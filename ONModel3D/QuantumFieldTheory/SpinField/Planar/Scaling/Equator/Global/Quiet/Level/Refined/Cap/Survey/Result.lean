module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuation criterion for the full limiting ring contribution on compact tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s

local notation "E₁" => ball c b
local notation "T₁" => ring c i o

open Refined.Dyadic (step)
open Refined.Section (charge)
open Refined.Boundary (multiplier multiplier_pos)
variable {N S L : Set ℂ} {p : ℂ} {A R r : ℝ} {n : ℕ} {Y : H →L[ℂ] H}
variable {U : Set ℝ} {Z : ℝ → H} {ε γ : ℝ}

open Cap.Reservoir (Schedule tail Sample)
variable [TopologicalSpace.SeparableSpace H] {F : H → ℝ}

theorem Face.record (w : Face G y s u c b δ i o (step t n) B F)
    (m : State G y s) (hx : ‖x‖ = 1) (ha : Window.Atoms W x T₁ (step t n/8)) :
    Sample W x G.vacuum u t E₁ T₁ n (F x) := by
  obtain ⟨κ,hκ,hκ',D,_,q,rfl⟩ := w.grid
  have h₁ := Window.detected (Reading.Detects.placed m.vacuum m.scale) T₁
    (div_pos q.mesh.step (by norm_num : (0:ℝ)<8))
  obtain ⟨g,hg⟩ := Window.fit q.mesh q.disk q.belt q.margin hx ha h₁
  exact ⟨κ,hκ,hκ',D,g,hg,unit hg⟩

theorem criterion (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (j : Pair W u c b δ i o) (ht : 0 < t) (ha : Select.Aligned u t E₁)
    (hb : Window.Room W (envelope u) B) (hd : Uniform W G.vacuum Z U)
    (hp : ∀ z ∈ U, Fast.Ready B G.vacuum (Z z) A) {z : ℝ} (hz : U ∈ 𝓝 z) :
    Fast.Local B G.vacuum Z (fun x => Window.mass W G.vacuum u (step t) E₁ T₁ (Z x)) z := by
  have he := Circles.ball c j.target.positive
  obtain ⟨D,_,hD⟩ := Refinement.length_exists he
  have hi : T₁ ⊆ envelope u := sdiff_subset.trans j.room
  have hw : Window.Room W T₁ B :=
    ⟨((m.net.placed m.scale).planar.isotone hi).trans hb.inside,
      hb.balls.mono fun _ hh _ hp => hh _ (closure_mono hi hp)⟩
  obtain ⟨P,hP,hg⟩ := growth m hr hΩ hy ho j ht ha hw hb.inside
  obtain ⟨C,γ,hγ,hs⟩ := schedules m hr ht j.target.ratio ha hw hd (fun p hp' =>
    ⟨(hp p hp').unit,_,mul_nonneg (by norm_num) (zero_le_one.trans (hp p hp').one),
      (hp p hp').prepares⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.and hs)
  refine ⟨U,hz,A,hp,fun ε hε => ?_⟩
  obtain ⟨l,hl,hc⟩ := accuracy ht hγ hε.1 D C
  refine ⟨P^l,one_le_pow₀ hP,31,?_⟩
  filter_upwards [eventually_ge_atTop N,hc] with n hn hn'
  have h₁ := hn.trans (Nat.le_mul_of_pos_left n hl)
  obtain ⟨F,hF,hf⟩ := (hN _ h₁).1
  rw [pow_mul] at hf
  refine ⟨F,hf,fun x hx => ?_⟩
  have h₂ := (hN _ h₁).2 x hx
  have h₃ := (hp _ hx).unit
  rw [Window.mass_unit h₃,abs_sub_comm]
  refine (h₂.tail m he hD ?_ (hF.record m h₃ (h₂.atoms _ le_rfl))).trans (by rwa [one_mul])
  intro p hp'
  obtain ⟨_,hL,_⟩ := (hN p (h₁.trans hp')).1
  exact ⟨_,hL.record m h₃ (h₂.atoms p hp')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
