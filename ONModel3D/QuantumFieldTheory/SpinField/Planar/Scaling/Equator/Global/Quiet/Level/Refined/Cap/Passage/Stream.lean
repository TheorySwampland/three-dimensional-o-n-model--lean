module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass relative entropy and a separated charge through a uniformly preparable family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

structure Stream (B : VonNeumannAlgebra H) (Ω : H) (X : ℕ → H) (x : H) (C : ℝ) : Prop where
  unit : ‖x‖ = 1
  units : ∀ n, ‖X n‖ = 1
  positive : 0 ≤ C
  limit : Tendsto X atTop (𝓝 x)
  original : Prepares B Ω x C
  prepares : ∀ n, Prepares B Ω (X n) C

theorem Stream.mono (h : Stream B Ω X x C) (hi : E ≤ B) : Stream E Ω X x C :=
  ⟨h.unit,h.units,h.positive,h.limit,h.original.mono hi le_rfl,fun n => (h.prepares n).mono hi le_rfl⟩

theorem Stream.relative (h : Stream B Ω X x C) (hΩ : ‖Ω‖ = 1) (hi : E ≤ B) :
    Tendsto (fun n => Corner.Mix.reading E (X n) Ω) atTop (𝓝 (Corner.Mix.reading E x Ω)) :=
  Transfer.reading hΩ h.unit h.units h.prepares h.limit hi

structure Charge (P Q E : VonNeumannAlgebra H) (X : ℕ → H) (x : H) : Prop where
  finite : chargeAt x P Q E ≠ ⊤
  all : ∀ n, chargeAt (X n) P Q E ≠ ⊤
  limit : Tendsto (fun n => (chargeAt (X n) P Q E).toReal) atTop (𝓝 (chargeAt x P Q E).toReal)

theorem Stream.charge (h : Stream B Ω X x C) (hp : SlitBound B Ω P Q E t) :
    Charge P Q E X x := by
  let : Nontrivial H := ⟨x,0,norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero)⟩
  have hx := slit_prepared h.positive h.original
  have hy n := slit_prepared h.positive (h.prepares n)
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp.charge hx h.unit),
    fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp.charge (hy n) (h.units n)),?_⟩
  let D := 26000*(t*(1+18*C)^3)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), D*r < ε := by
    have hd : Tendsto (fun r => D*r) (𝓝[>] (0:ℝ)) (𝓝 (D*0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul D
    exact hd.eventually_lt_const (by rw [mul_zero]; exact hε)
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,⟨hr,ht⟩,hu⟩ := ((hpos.and
    ((eventually_lt_nhds zero_lt_one).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).and h₁).exists
  change 0 < r at hr
  filter_upwards [Metric.tendsto_nhds.mp h.limit _ (pow_pos hr 8)] with n hn
  rw [dist_eq_norm] at hn
  rw [Real.dist_eq]
  exact (hp.compare (hy n) hx hr ht.le (h.units n) h.unit hn.le).trans_lt hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
