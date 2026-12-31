module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Path

/-! All three choices, the inner collar, the microscopic
menu and the rate, precede the small parameter. The remaining
law can use any complete space for the multi-site sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p


open Menu (Signal Chosen)
variable {β N e : ℕ} {C : ℝ} {D : ℕ → ℝ} (s : Signal A X.F u Δ σ)

variable {δ : ℝ} {a : ℕ} (w : Collar X.F u r δ a)

def Viable (a β e : ℕ) (r δ C θ : ℝ) (w : Collar X.F u r δ a) : Prop :=
  ∀ (j n b : ℕ) (D : ℕ → ℝ) (z : Chosen X s r β j n e b C D)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (start : ℝ → L → W × V) (advance : ℝ → W × V → W × V),
    Multi.Law z.Y.J (w.step X.m (level X β e) (e-a)) ((X.F.ratio.val)^e) d start advance →
    ∃ K > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ (v : L) (B : ℕ → W × V),
      ‖v‖ ≤ K*‖t‖ ∧ (∀ i, ‖B i‖ ≤ K*‖t‖*θ^i) ∧
      B 0 = start t v ∧ (∀ i, B (i+1) = advance t (B i)) ∧
      ∀ x, 1/2 ≤ 1 + z.Y.probe x v

theorem viable (hd : (N:ℝ)+4 < d) (hβ : X.F.period = width β) (hC : 1 ≤ C) :
    ∀ᶠ e : ℕ in atTop, ∃ θ ∈ Set.Ioo (0:ℝ) (((width (level X β e):ℝ)^(N+1))⁻¹),
      Viable X s a β e r δ C θ w := by
  obtain ⟨P,B,hP,_,hh⟩ := depths (m := X.m) w X.large X.radius hd
    (zero_le_one.trans hC) (Module.finrank ℝ L)
  filter_upwards [hh,eventually_gt_atTop a] with e he hg
  have hw := level_eq X hβ (Nat.zero_lt_of_lt hg)
  refine ⟨rate (X.F.ratio.val^e) B d,by rw [hw]; exact ⟨he.1.rate_pos,he.1.fast⟩,?_⟩
  intro j n b D z V _ _ _ start advance hl
  obtain ⟨c,hj,ht⟩ := Acceleration.array X hw w.shift z.Y.right hC z.column
  have hq (x : L) : X.m.Q (w.step X.m (level X β e) (e-a) (X.m.S x)) =
      X.m.Q (c.step e (X.m.S x)) := by
    rw [ht,w.projected (model X) (by omega),Nat.add_sub_of_le hg.le]
  obtain ⟨t,hj',_,_,ht'⟩ := he.2 _ c hq
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  obtain ⟨K,hK,h⟩ := hl.path (t.bounds hP he.1.pos) (one_le_pow₀ hP) he.1
    (hj'.trans hj) ht'
  refine ⟨K,hK,?_⟩
  filter_upwards [h (D (e-n))] with t hh
  obtain ⟨v,B,hv,hB,h₀,h₁,h₂⟩ := hh
  exact ⟨v,B,hv,hB,h₀,h₁,fun x => h₂ _ (z.probe x)⟩

theorem selected {ι : Type} {l : Filter ι} {g b : ι → ℕ}
    (hd : (N:ℝ)+4 < d) (hr : 0 < r)
    (hl : s.Leg X.h X.c) (hβ : X.F.period = width β)
    (hg : Tendsto g l atTop) (hb : Tendsto b l atTop) :
    ∃ j n, ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ i in l,
      Nonempty (Chosen X s r β j n (g i) (b i) C D) ∧
      ∃ θ ∈ Set.Ioo (0:ℝ) (((width (level X β (g i)):ℝ)^(N+1))⁻¹),
        Viable X s a β (g i) r δ C θ w := by
  obtain ⟨j,n,hs⟩ := Menu.exists_size X.h.fit hr ((le_abs_self _).trans w.shift)
  obtain ⟨C,hC,D,hh⟩ := Menu.choose X s hs hl hβ hg hb
  exact ⟨j,n,C,hC,D,hh.and (hg.eventually (viable X s w hd hβ hC))⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
