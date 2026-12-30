module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of one symmetric letter function along a chain. The first
levels, on which the function is longer than the free margin, only bring
the number of cells of the covered block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Recovery.Layer.Band.Tree (one combine extent power width_combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

theorem card_extent (m k : ℕ) :
    ((box m).card:ℝ)*(box (core m k)).card = (box (extent m k)).card := by
  rw [core_extent,box_card,box_card,box_card]
  have h := width_combine m (core m k)
  unfold width at h
  rw [h]
  push_cast
  ring

theorem core_radius {m : ℕ} {ℓ : ℕ → ℕ} (hℓ : ∀ i, ℓ (i+1) = combine m (ℓ i)) (k : ℕ) :
    ℓ k = combine (core m k) (ℓ 0) := by
  cases k with
  | zero => simp [core,combine]
  | succ k => exact family_radius hℓ k

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]

theorem change_continuous {ℓ M ρ r : ℕ} {P : Recovery.Letter.Sensor B 0 ℓ}
    (hc : ∀ i b, Continuous fun σ => ((reader P).read σ i).mass b)
    {T : Site → Recovery.Letter.Word B M → Law B} (hT : Central M ρ T) {F : (Site → B) → ℝ}
    (hF : DependsOn F (box r : Set Site)) (b : B) :
    Continuous fun σ => startChange (reader P) T F σ b :=
  continuous_finsetSum _ fun d _ => (poly_continuous hc (covariance_poly hT hF d b)).sub
    ((poly_continuous hc (patch_depends hF d)).mul (poly_continuous hc (zone_depends hT 0 b)))

theorem Stage.layer_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ m : ℕ, ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a j r : ℕ}, a+j ≤ n → r ≤ core m j → ∀ {F : (Site → B) → ℝ} {e : ℝ}, 0 < e →
      DependsOn F (box r : Set Site) → (∀ w, |F w| ≤ e) → (∀ g w, F (carry β g w) = F w) →
      ∀ {G : Hilbert (q a)}, ⇑G =ᵐ[(q a).toMeasure] F → ∫ w, F w ∂(q a).toMeasure = 0 →
      ∃ b : ℕ → E, (∀ i < a+j+1, b i = 0) ∧ ∀ l, a+j+l ≤ n →
        Decays (q (a+j+l+1)) (2*k) d (D*((box (extent m j)).card*(2*e))*ρ^l)
          (canon (h.reported (a+j+l+1)).entries_pos (h.run Λ a G b (a+j+l+1))) ∧
        (a+j+l < n → ‖b (a+j+l+1)‖ ≤ C*((box (extent m j)).card*(2*e))*(1/2)^l) := by
  obtain ⟨δ₀,hδ₀,hdecay⟩ := letter_decay_uniform (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun m {C} hC k hk κ hκ => ?_⟩
  have hq : 0 < 17*width m := Nat.mul_pos (by norm_num) (width_pos m)
  obtain ⟨d,hd,D,hD,ρ,hρ,hdecay⟩ := hdecay hq m hC k hk κ hκ
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ a j r haj hr F e he hF hFe hinv G hG hz
  let T := power (Terminal.rule h.interior) j
  let X := inputValue (P a) m (core m j) F
  let V := startChange (reader (P a)) T F
  have hT : Central (extent m j) (width (core m j)*s) T := power_central h.le h.central j
  have hgrow (i : ℕ) : ℓ (a+(i+1)) = combine m (ℓ (a+i)) := h.grow (a+i)
  have hcore : ℓ (a+j) = combine (core m j) (ℓ a) := core_radius (ℓ := fun i => ℓ (a+i)) hgrow j
  have hext : ℓ (a+j+1) = combine (extent m j) (ℓ a) := family_radius (ℓ := fun i => ℓ (a+i)) hgrow j
  have hwidth : width (core m j)*width (ℓ a) = width (ℓ (a+j)) := by
    rw [hcore,width_combine,Nat.mul_comm]
  have hmargin : 2*r ≤ width (core m j)*s := by
    have h₁ : 2*core m j ≤ width (core m j) := by unfold width; omega
    exact (Nat.mul_le_mul_left 2 hr).trans (h₁.trans (Nat.le_mul_of_pos_right _ h.one_le))
  have hrep := h.reported a
  have hXmem : X ∈ Even ν := input_even hν
    (cell_even hrep (h.covariant a) (h.continuous a) hF hinv hz) m (core m j)
  have hXs : DependsOn X (box (width (ℓ (a+j))) : Set Site) := hwidth ▸ input_support hF hr m
  have hVmem : V ∈ 𝒱 (a+j) := by
    refine h.member (a+j) V (fun b => change_continuous (h.continuous a) hT hF b) (fun b => ?_)
      (fun σ => ?_) (change_covariant (h.covariant a) hT (natural_power h.natural j) hF hinv)
    · rw [hext]
      exact startChange_support hmargin (margin_extent h.le j) hT hF b
    · change ∑ b, startChange (reader (P a)) T F σ b = 0
      unfold startChange
      rw [sum_comm]
      exact sum_eq_zero fun x _ => covariance_zero _ _ hT hF x
  let L := (box (extent m j)).card*(2*e)
  have hL : 0 < L := by
    unfold L
    have : 0 < (box (extent m j)).card := card_pos.mpr ⟨0,Construction.WallGate.origin_mem _⟩
    positivity
  have hXb (σ : Ω) : |X σ| ≤ L := by
    refine (input_bound hF hFe m (core m j) σ).trans ?_
    rw [← mul_assoc,card_extent]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) (Nat.cast_nonneg _)
  have hVb (σ : Ω) : total V σ ≤ L := change_total hT hF hFe σ
  let S (i : ℕ) := evolve K c (fun l => ℓ (a+j+l+1)) (fun l => width (ℓ (a+j+l)))
    (fun l => width (ℓ (a+j+l))) (fun l => reader (P (a+j+l+1))) (fun l => low (a+j+l))
    (fun l => coef (a+j+l)) X V i
  let b (i : ℕ) : E := if a+j+1 ≤ i then coef (i-1) (S (i-1-(a+j))).1 else 0
  have hb₀ (i : ℕ) (hi : i < a+j+1) : b i = 0 := ite_eq_right (by omega)
  have hb (i : ℕ) : b (a+j+i+1) = coef (a+j+i) (S i).1 := by
    have h₁ : b (a+j+i+1) = coef (a+j+i+1-1) (S (a+j+i+1-1-(a+j))).1 := ite_eq_left (by omega)
    rw [h₁,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
  have hstart : startValue (reader (P a)) (extent m j) F =
      spread (grid (width (ℓ (a+j))) m) X := by
    rw [core_extent,start_spread hrep.repeated hF,hwidth]
  have hreads : Reads (reader (P (a+j+1))) ν (h.run Λ a G b (a+j+1))
      (spread (grid (width (ℓ (a+j))) m) X) V := by
    have h₁ := h.run_tower (Λ := Λ) (a := a) (k := j+1) (by omega) G hb₀
    have h₂ := tower_reads (ℓ := fun i => ℓ (a+i)) (P := fun i => P (a+i)) (q := fun i => q (a+i))
      (n := n+1-a) h.interior h.one_le h.le h.central hgrow
      (fun i hi σ => h.rule (a+i) (by omega) σ) (fun i => h.reported (a+i))
      (fun i => h.homogeneous (a+i)) (k := j) (by omega) (fun i hi => h.push (a+i) (by omega)) hr hF hG
    change Reads (reader (P (a+j+1))) ν (h.run Λ a G b (a+(j+1))) _ _
    rw [h₁,← hstart]
    exact h₂
  have hresult := hdecay (fun i => h.reported (a+j+i+1)) (fun i => h.homogeneous (a+j+i+1))
    (fun i (hi : i < n-(a+j)) => h.push (a+j+i+1) (by omega))
    (Λ := fun i x => Λ (a+j+i+1) x) (fun i => h.run Λ a G b (a+j+i+1)) hδ
    (h.course.shift (a := a+j) (n' := n-(a+j)) (by omega)) (by
      change width (ℓ (a+j))*m ≤ ℓ (a+j+1)
      rw [h.grow,Nat.mul_comm]
      exact Nat.le_add_right _ _) hη hXmem (Even.bounded hXmem) hXs hVmem hL hXb hVb
    (fun i hi x => hΛ (a+j+i) (by omega) x) hreads (fun i hi => by
      change h.run Λ a G b (a+j+i+1+1) = _
      rw [h.run_step (show a ≤ a+j+i+1 by omega),h.next_eq (show a+j+i+1 < n+1 by omega),hb i])
  refine ⟨b,hb₀,fun l hl => ?_⟩
  obtain ⟨h₁,h₂⟩ := hresult l (by omega)
  refine ⟨h₁,fun hl' => ?_⟩
  rw [hb l]
  exact h₂ (by omega)

theorem Stage.layer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) (m : ℕ) {C : ℝ}
    (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a j r : ℕ}, a+j ≤ n → r ≤ core m j → ∀ {F : (Site → B) → ℝ} {e : ℝ}, 0 < e →
      DependsOn F (box r : Set Site) → (∀ w, |F w| ≤ e) → (∀ g w, F (carry β g w) = F w) →
      ∀ {G : Hilbert (q a)}, ⇑G =ᵐ[(q a).toMeasure] F → ∫ w, F w ∂(q a).toMeasure = 0 →
      ∃ b : ℕ → E, (∀ i < a+j+1, b i = 0) ∧ ∀ l, a+j+l ≤ n →
        Decays (q (a+j+l+1)) (2*k) d (D*((box (extent m j)).card*(2*e))*ρ^l)
          (canon (h.reported (a+j+l+1)).entries_pos (h.run Λ a G b (a+j+l+1))) ∧
        (a+j+l < n → ‖b (a+j+l+1)‖ ≤ C*((box (extent m j)).card*(2*e))*(1/2)^l) := by
  obtain ⟨δ,hδ,h⟩ := Stage.layer_uniform (E := E) hν hH hp
  exact ⟨δ,hδ,h m hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
