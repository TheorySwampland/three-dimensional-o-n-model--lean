module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Ordinary

/-! Choose one resolution threshold for all ordinary slots and
all their inverse matrices, including an entire next-depth test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Filter Finset WordJet PowerSeries Real
open Meet.Weight (start)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {A : ℕ → ℝ} {N : ℕ → ℕ}
    {L j k : ℕ} {H K M ε δ c C : ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : ℕ → F.Tone → ℝ}

variable (h : Ordinary l F b A N p R ε C K c)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (hb : ∀ t : F.Tone, (b.scheme (form t)).Bounded L H)

structure Room (F : Flow.Frame κ) (b : Book κ) (ε C K c : ℝ)
    (L : ℕ) (H : ℝ) : Prop where
  one : 1 ≤ C
  valid : ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t), Valid b t ε j
  small : ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t), exp (-c*j) * Cut.Wall.feeAt κ L H K ≤ 1

omit [NormedSpace ℝ X] in
include h hA hB hm in
theorem Ordinary.room (L : ℕ) (H : ℝ) :
    ∃ D ≥ C, Room F b ε D K c L H := by
  obtain ⟨D,hD,hd⟩ := hm.ready b.base hA hB b.small
  obtain ⟨E,hE,he⟩ := enlarge (F := F) (close_room h.decay (Cut.Wall.feeAt κ L H K))
    (h.threshold.trans (le_max_left C D))
  refine ⟨E,(le_max_left ..).trans hE,⟨hD.trans ((le_max_right ..).trans hE),?_,he⟩⟩
  exact fun t j hj => hd t j ((Layer.later (F.size_nonneg t) ((le_max_right ..).trans hE)).trans hj)

variable {r : Realization b t} {f : Words t → Direction}

theorem Initial.next (hi : Initial b t ε (j+1) r f K (exp (-c*((j+1:ℕ):ℝ))))
    (hK : 1 ≤ K) (hc : 0 < c) : Initial b t ε j r f K (exp (-c*j)) := by
  refine ⟨fun w hw => hi.source w (ready_next hw),fun w hw => hi.target w (ready_next hw),?_⟩
  intro w hw
  exact (hi.close w (ready_next hw)).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_succ _)) (neg_nonpos.mpr hc.le)))
    (pow_nonneg (zero_le_one.trans hK) _))

omit [Fintype κ] [DecidableEq κ] in
theorem Controlled.next (hc : Controlled t ε (j+1) k f K (M*exp (δ*((j+1:ℕ):ℝ)))) :
    Controlled t ε j k f K (M*exp δ*exp (δ*j)) := by
  intro w hw
  have he := hc w (ready_next hw)
  rwa [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm _ δ,exp_add,← mul_assoc] at he

def ceiling (K A : ℝ) := max K (max 4 (2*A))

theorem ceiling_bounds (K A : ℝ) :
    K ≤ ceiling K A ∧ 4 ≤ ceiling K A ∧ 2*A ≤ ceiling K A :=
  ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
