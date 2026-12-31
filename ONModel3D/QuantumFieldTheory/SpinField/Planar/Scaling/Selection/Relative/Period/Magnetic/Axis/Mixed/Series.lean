module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Channel

/-! Local expansions for the separate sectors, with the resonance included explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)



open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector place extend)
open UniqueCFT.Rigidity.Ward (pairAt nearby extendSlots LocalExpansion TripleExpansion)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated positions columnLabel neutral kernel outputKernel)

variable {a M} {q : ℕ} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


variable {d : ℕ} (W : (Fin r ⊕ Fin 2) → Label s)

def readBand (V : Spectrum s T) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin q)
    (e₀ : ℝ) (y : Fin d → Jet ℂ n) (e : {e : ℝ // e ∈ insert e₀ (Band.levels v T)}) (x : Region q) :
    LevelTable v d n T e.1 →L[ℝ] Jet ℂ n :=
  (rows W (lower a M ψ) V e.1 x c i).comp (tableRow v T e.1 y)

theorem local_series (hW : ∀ j, W (.inl j) = Smooth.neutral p w j) (h : Available s)
    (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : Fin d → Jet ℂ n) (D : Fin d → Label s) (e₀ : ℝ)
    (he : ∀ {T} (V : Spectrum s T) (e : ℝ) (z : Vector) (j : Band.EnergyIndex v T e),
      outputRow p w ψ u W V e z (c i) j = ∑ l, y l * legJet p w ψ u V j (D l) z)
    {K : Set (Region (q+1))} (hK : IsCompact K) (hd : K ⊆ separated (q+1)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T,
      LocalExpansion K (nearby (incoming a M W (lower a M ψ) (q+1)) (pad r n u) c i)
        (readBand ψ W V c i e₀ y) fun _ z l j => legJet p w ψ u V j (D l) z := by
  obtain ⟨T₀,h₀⟩ := expansion p w ψ u W hW h c i hK hd
  refine ⟨T₀,fun T hT V => ?_⟩
  obtain ⟨ε₁,hε₁,C,hC,h₁⟩ := h₀ T hT V
  obtain ⟨ε₂,hε₂,h₂⟩ := near_separated i hK hd
  refine ⟨fun e => continuousOn_pi.mpr fun l => continuousOn_pi.mpr fun j =>
    legJet_continuous p h V j (D l),min ε₁ ε₂,C,lt_min hε₁ hε₂,hC,fun x hx => ⟨?_,fun z hz hz' => ?_⟩⟩
  · have hc : ContinuousOn (fun z : Vector => mixed a M W (lower a M ψ) (q+1+1)
        (front (positions x i+z) x) (Fin.cons (pad r n u) c)) {z | 0 < ‖z‖ ∧ ‖z‖ < min ε₁ ε₂} :=
      (smooth a M W (lower a M ψ) h (Fin.cons (pad r n u) c)).continuousOn.comp
        ((front_continuous x).comp (continuous_const.add continuous_id)).continuousOn
          fun z hz => h₂ x hx z hz.1 (hz.2.trans_le (min_le_right _ _))
    refine hc.congr fun z _ => ?_
    exact incoming_extend a M W (lower a M ψ) x _ c u
  · let F (e : ℝ) := rows W (lower a M ψ) V e x c i (outputRow p w ψ u W V e z (c i))
    have heq : ∑ e ∈ insert e₀ (Band.levels v T), F e = ∑ e ∈ Band.levels v T, F e := by
      by_cases h₃ : e₀ ∈ Band.levels v T
      · rw [insert_eq_of_mem h₃]
      · rw [Finset.sum_insert h₃]
        have h₄ : F e₀ = 0 := by
          refine (rows_apply W (lower a M ψ) V x c i _).trans (sum_eq_zero fun k _ => ?_)
          rw [sum_eq_zero fun j _ => (h₃ (Band.level_mem j)).elim,mul_zero]
        rw [h₄,zero_add]
    have ht := h₁ x hx z hz (hz'.trans_le (min_le_left _ _))
    refine le_trans (le_of_eq (congrArg norm (congrArg (_ - ·) ?_))) ht
    refine Eq.trans ?_ ((sum_coe_sort (insert e₀ (Band.levels v T)) F).trans heq)
    refine sum_congr rfl fun e _ => congrArg (rows W (lower a M ψ) V e.1 x c i) ?_
    exact funext fun j => (he V e.1 z j).symm

open Short.Spin (Seed label)
variable (V : Spectrum s 3) (f : Seed v)

set_option maxHeartbeats 600000 in
theorem neutral_series (h : Available s) (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : Fin r → Jet ℂ n) (hy : c i = pad r n y) {K : Set (Region (q+1))}
    (hK : IsCompact K) (hd : K ⊆ separated (q+1)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ L : Spectrum s T,
      LocalExpansion K (nearby (incoming a M (labels p w (label V f)) (lower a M ψ) (q+1)) (pad r n u) c i)
        (readBand ψ (labels p w (label V f)) L c i 3 y)
        fun e => levelTable p w ψ u L e.1 := by
  refine local_series p w ψ u _ (fun _ => rfl) h c i y (Smooth.neutral p w) 3 ?_ hK hd
  intro T L e z j
  have hz (l : Fin 2) : pad r n y (.inr l) = 0 := rfl
  rw [hy,outputRow,Fintype.sum_sum_type]
  simp only [hz,zero_mul,sum_const_zero,add_zero]
  rfl

set_option maxHeartbeats 600000 in
theorem spin_series (h : Available s) (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : Fin 2 → Jet ℂ n) (hy : c i = spin r n y) {K : Set (Region (q+1))}
    (hK : IsCompact K) (hd : K ⊆ separated (q+1)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ L : Spectrum s T,
      LocalExpansion K (nearby (incoming a M (labels p w (label V f)) (lower a M ψ) (q+1)) (pad r n u) c i)
        (readBand ψ (labels p w (label V f)) L c i Δ y)
        fun e => Axis.table p w ψ u V f L e.1 := by
  refine local_series p w ψ u _ (fun _ => rfl) h c i y (label V f) Δ ?_ hK hd
  intro T L e z j
  have hz (l : Fin r) : spin r n y (.inl l) = 0 := rfl
  rw [hy,outputRow,Fintype.sum_sum_type]
  simp only [hz,zero_mul,sum_const_zero,zero_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
