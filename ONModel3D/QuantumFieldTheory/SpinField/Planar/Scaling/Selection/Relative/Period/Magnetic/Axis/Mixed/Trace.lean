module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Contact

/-! An annulus at the resonant output acts by a matrix on a neutral label and by a scalar on a spin. -/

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
open UniqueCFT.Rigidity.Profile (Vector Cutoff)
open UniqueCFT.Rigidity.Ward (annulus annulus_map part Traces)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {χ : Vector → ℝ} {ρ T : ℝ} (V : Spectrum s 3) (f : Seed v)

def ShellValue (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (χ : Vector → ℝ) (J : ℝ → Jet ℂ n) : Prop :=
  ∀ t : ℝ, ∀ {T : ℝ} (L : Spectrum s T) (j : Band.EnergyIndex v T Δ) (i : Fin 2),
    annulus χ (legJet p w ψ u L j (label V f i)) t =
      J t * Pair.jetRead a M (lower a M ψ) (L.entry a M j ((label V f i).input 0))

theorem spin_continuous (h : Available s) (L : Spectrum s T) :
    ContinuousOn (Axis.table p w ψ u V f L Δ) {x | x ≠ 0} :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => legJet_continuous p h L j (label V f i)

theorem neutral_continuous (h : Available s) (L : Spectrum s T) :
    ContinuousOn (levelTable p w ψ u L 3) {x | x ≠ 0} :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    legJet_continuous p h L j (Smooth.neutral p w i)

theorem annulus_entry {d : ℕ} {e : ℝ} {F : Vector → LevelTable v d n T e}
    (hχ : Cutoff χ ρ) (hF : ContinuousOn F {x | x ≠ 0}) (t : ℝ) (i : Fin d)
    (j : Band.EnergyIndex v T e) :
    annulus χ F t i j = annulus χ (fun x => F x i j) t :=
  annulus_map hχ hF ((ContinuousLinearMap.proj («R» := ℝ) («φ» := fun _ : Band.EnergyIndex v T e => Jet ℂ n) j).comp
    (ContinuousLinearMap.proj («R» := ℝ) («φ» := fun _ : Fin d => Band.EnergyIndex v T e → Jet ℂ n) i)) t

set_option maxHeartbeats 600000 in
theorem spin_annulus (h : Available s) (hχ : Cutoff χ ρ) {J : ℝ → Jet ℂ n}
    (hJ : ShellValue p V f w ψ u χ J) (L : Spectrum s T) (hd : Δ ≤ T)
    {x : Region (q+1)} (hx : x ∈ separated (q+1))
    (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : Fin 2 → Jet ℂ n) (t : ℝ) :
    let W := labels p w (label V f)
    readBand ψ W L c i Δ y (Axis.resonance v T) x (annulus χ (Axis.table p w ψ u V f L Δ) t) =
      mixed a M W (lower a M ψ) (q+1) x (Function.update c i (spin r n (scalarAction (J t) y))) := by
  intro W
  rw [← rows_spin W _ h L hd hx c i (fun _ => rfl)]
  refine congrArg (rows W (lower a M ψ) L Δ x c i) (funext fun j : Band.EnergyIndex v T Δ => ?_)
  change ∑ l, y l * annulus χ (Axis.table p w ψ u V f L Δ) t l j = _
  refine sum_congr rfl fun l _ => ?_
  rw [annulus_entry hχ (spin_continuous (w := w) (ψ := ψ) (u := u) p V f h L) t l j]
  change y l * annulus χ (legJet p w ψ u L j (label V f l)) t =
    Pair.jetRead a M (lower a M ψ) (L.entry a M j ((label V f l).input 0)) *
      (J t * y l)
  rw [hJ t L j l]
  ring

set_option maxHeartbeats 600000 in
theorem neutral_annulus (h : Available s) (hχ : Cutoff χ ρ) (L : Spectrum s T) (hd : 3 ≤ T)
    {x : Region (q+1)} (hx : x ∈ separated (q+1))
    (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : Fin r → Jet ℂ n) (t : ℝ) {G : Fin r → Fin r → Jet ℂ n}
    (hG : ∀ (j : Band.EnergyIndex v T 3) (l : Fin r),
      annulus χ (legJet p w ψ u L j (Smooth.neutral p w l)) t =
        ∑ q, (lower a M ψ (L.entry a M j ((Smooth.neutral p w q).input 0))).val*G q l) :
    let W := labels p w (label V f)
    readBand ψ W L c i 3 y (three v T) x (annulus χ (levelTable p w ψ u L 3) t) =
      mixed a M W (lower a M ψ) (q+1) x (Function.update c i (pad r n (columnMatrix G y))) := by
  intro W
  rw [← rows_pad W _ h L hd hx c i (fun _ => rfl)]
  refine congrArg (rows W (lower a M ψ) L 3 x c i) (funext fun j : Band.EnergyIndex v T 3 => ?_)
  change ∑ l, y l * annulus χ (levelTable p w ψ u L 3) t l j =
      ∑ l, (lower a M ψ (L.entry a M j ((Smooth.neutral p w l).input 0))).val *
        (∑ k, G l k * y k)
  simp only [annulus_entry hχ (neutral_continuous (w := w) (ψ := ψ) (u := u) p h L),levelTable,hG,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem scalar_slot (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (W : (Fin r ⊕ Fin 2) → Label s) (x : Region q) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n)
    (i : Fin q) (y : Fin 2 → Jet ℂ n) (j : Jet ℂ n) (hy : c i = spin r n y) :
    mixed a M W φ q x (Function.update c i (spin r n (scalarAction j y))) =
      j * mixed a M W φ q x c := by
  have he (l : Fin r ⊕ Fin 2) : spin r n (scalarAction j y) l = j * c i l := by
    rw [hy]
    cases l with
    | inl k => exact (mul_zero _).symm
    | inr k => rfl
  rw [update,mixed,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h₁ : ∏ l, c l (k l) = c i (k i)*∏ l ∈ univ \ {i}, c l (k l) := by
    rw [← mul_prod_erase univ (fun l => c l (k l)) (mem_univ i),← sdiff_singleton_eq_erase]
  rw [he,h₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
