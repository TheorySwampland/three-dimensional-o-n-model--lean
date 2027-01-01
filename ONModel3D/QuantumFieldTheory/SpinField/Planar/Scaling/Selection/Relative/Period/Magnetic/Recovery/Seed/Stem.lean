module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Mature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Combine

/-! Local observables on complete lattice words for an ordinary parent and a translated insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

def emission (K : Reference.Channel (width m) J) (n : ℕ) (l : ℝ) (d : ℕ) (c : J)
    (y : Site → J) :=
  algebraMap ℝ (Jet ℂ n) (chance K (l := l) d (fun t => y (arrive 0 t)) c)

def translated (H : (↥D → J) → Jet ℂ n) (i : Site) (y : Site → J) :=
  H fun w => y (i+w.val)

def coupled (K : Reference.Channel (width m) J) (l : ℝ) (d : ℕ)
    (H : (↥D → J) → Jet ℂ n) (i : Site) (c : J) (y : Site → J) :=
  translated H i y * emission K n l d c y

theorem emission_total (hk : ∀ a : Child m l → J, ∑ c, probability K c a = 1)
    (n d : ℕ) (y : Site → J) : ∑ c, emission K n l d c y = 1 := by
  rw [show (∑ c, emission K n l d c y) = _ from (map_sum (algebraMap ℝ (Jet ℂ n))
    (fun c => chance K (l := l) d (fun p => y (arrive 0 p)) c) univ).symm]
  rw [chance_total hk,map_one]

theorem emission_step (K : Reference.Channel (width m) J) (n : ℕ) (l : ℝ)
    (d : ℕ) (j : J) (y : Site → J) :
    emission K n l (d+1) j y =
      ∑ a : Child m l → J, probability K j a •
        ∏ i, emission K n l d (a i) (fun z => y (shiftChild m l d i + z)) := by
  simp only [emission,chance,arrive_step,map_sum,map_mul,map_prod]
  exact sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm

structure Stable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (J → Mass F q)) (Q : Probes n F q) (K : Reference.Channel (width m) J)
    (l : ℝ) : Prop where
  active : ∃ A : Layout F q q (Report.zone m l).card,
    Cells m 1 (Full.position m l) A ∧ ∀ j, (∑ a : Child m l → J, probability K j a •
      multiply n (A.product η hA hq) (fun i => letter U (a i))) - letter U j ∈ kernel Q
  period : ∃ p : ℤ, (width m:ℝ) = F.period^p
  positive : 0 < q
  total : ∀ a : Child m l → J, ∑ c, probability K c a = 1
  empty : ∑ c, letter U c = Power.pure 1 (point η (Initial.Place.blank F q))

variable {Q : Probes n F q}
    (g₀ : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)

include g₀ hr in
theorem Stable.ordinary (h : Stable η hA hq U Q K l) (d : ℕ) (j : J) :
    Displays η hA hq U Q (pitch m d) (crown m l d) (emission K n l d j) (letter U j) := by
  obtain ⟨A,hc,hk⟩ := h.active
  let T := hc.canopy hq h.period
  refine ⟨T.stage d,fun z => algebraMap ℝ (Jet ℂ n) (privateLaw K l d z j),
    T.grid d,fun _ => rfl,?_⟩
  simpa only [neg_sub,Canopy.bundle] using (kernel Q).neg_mem (mature g₀ hr hA hq h.positive U T hc hk d j)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
