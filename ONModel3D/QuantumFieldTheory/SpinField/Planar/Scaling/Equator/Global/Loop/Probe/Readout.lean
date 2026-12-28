module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Impulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

/-! A single assignment of pole and positive-base readings to each
magnetic law supplies both the integer loop sequence and the two
measurements used in the pressure comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Critical NonGaussian
open Selection.Speed (spacing)

def Tracks (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (I : Set ℝ) (G : ℝ → ℝ → ℝ) (g : FieldLaw 2 → ℝ → ℝ) : Prop :=
  ∀ (t : ℕ → ℝ) (P : FieldLaw 2), Tendsto t atTop atTop →
    Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P) →
    ∀ κ ∈ I, ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[I] κ) →
      Tendsto (fun i => G (u i * exp (t i)) (exp (t i))) atTop (𝓝 (g P κ))

structure Readout (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (F : Finset Sweep.Site → ℝ) (I : Set ℝ) where
  sector : I ⊆ Ioo (1/2:ℝ) 2
  J : FieldLaw 2 → ℝ → ℝ
  D : FieldLaw 2 → ℝ → ℝ → ℝ → ℝ → ℝ
  poles : Tracks ν S p I (Ratio.pole F) J
  piece : ∀ x u y, Ratio.Slot x u y →
    Tracks ν S p I (fun R r => Lattice.charge F (R+r) r x u y) (fun P κ => D P κ x u y)

namespace Readout

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {F : Finset Sweep.Site → ℝ} {I : Set ℝ} {M : ℝ}
    {t : ℕ → ℝ} {P : FieldLaw 2} (H : Readout ν S p F I)

def measure (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P)) :
    Ratio.Measurement F (exp ∘ t) I where
  J := H.J P
  D := H.D P
  sector := H.sector
  large := tendsto_exp_atTop.comp ht
  poles κ hκ := by
    apply tendsto_of_seq_tendsto
    intro z hz
    exact H.poles _ P (ht.comp hz.fst) (hl.comp hz.fst) κ hκ _ hz.snd
  piece κ hκ x u y hs := by
    apply tendsto_of_seq_tendsto
    intro z hz
    exact H.piece x u y hs _ P (ht.comp hz.fst) (hl.comp hz.fst) κ hκ _ hz.snd

def base (P : FieldLaw 2) (κ : ℝ) :=
  H.J P κ - 2 * ∑ j ∈ Finset.Ioc (4:ℕ) 12,
    H.D P κ angleWidth (3*angleWidth) (((j:ℝ)-4)*angleWidth)

def circle (n : ℕ) (P : FieldLaw 2) (κ : ℝ) :=
  H.J P κ - 2 * ∑ j ∈ Finset.Ioc (4*n) (12*n),
    H.D P κ (Loop.arc n) (Loop.arc n) (((j:ℝ)-2)*Loop.arc n)

def cover (j : ℕ) (P : FieldLaw 2) (κ : ℝ) := H.base P κ - H.circle (j+5) P κ

theorem tracks_impulse : Tracks ν S p I (impulse F) H.base := by
  intro t P ht hl κ hκ u hu
  have hc := tendsto_finsetSum (Finset.Ioc (4:ℕ) 12) fun j hj =>
    H.piece _ _ _ (slot hj) t P ht hl κ hκ u hu
  refine ((H.poles t P ht hl κ hκ u hu).sub (hc.const_mul 2)).congr' ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with i hi
  exact (impulse_eq F ((H.measure ht hl).gap hi (exp_pos _))).symm

theorem tracks_value (hb : SiteBound F M) {n : ℕ} (hn : 0 < n) :
    Tracks ν S p I (fun R r => Lattice.value F R r n) (H.circle n) := by
  intro t P ht hl κ hκ u hu
  have hm := (H.measure ht hl).limit hb hκ hn
  change Tendsto (fun z : ℕ × ℝ => Lattice.value F (z.2*exp (t z.1)) (exp (t z.1)) n)
    (atTop ×ˢ 𝓝[I] κ) (𝓝 (H.circle n P κ)) at hm
  have hh : Tendsto (fun i => (i,u i)) atTop (atTop ×ˢ 𝓝[I] κ) :=
    (tendsto_id : Tendsto (fun i : ℕ => i) atTop atTop).prodMk hu
  simpa only [Function.comp_def] using hm.comp hh

theorem tracks_cap (hb : SiteBound F M) (j : ℕ) :
    Tracks ν S p I (fun R r => cap F R r j) (H.cover j) := by
  intro t P ht hl κ hκ u hu
  exact (H.tracks_impulse t P ht hl κ hκ u hu).sub
    (H.tracks_value hb (by omega : 0 < j+5) t P ht hl κ hκ u hu)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
