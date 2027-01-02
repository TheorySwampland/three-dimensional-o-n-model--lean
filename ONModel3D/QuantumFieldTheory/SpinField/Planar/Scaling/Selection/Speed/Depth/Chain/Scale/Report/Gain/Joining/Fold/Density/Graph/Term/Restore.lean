module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Mobile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Near

/-! Only finitely many legs can touch a valid insertion sphere. Keep the analytic table on the rest of its domain and use the measured formula on the measurable part where it applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}

open Real (exp)


variable {D : Budget P} {K H : Table.Map F.Tone → P → ℝ} {T U : Sample X P}

def restrict {U : Set P} (hu : MeasurableSet U) : Table.Map P →L[ℝ] Table.Map P :=
  Flow.pullback id measurable_id (U.indicator 1) (measurable_one.indicator hu)
    zero_le_one fun p => by rw [Set.indicator]; split <;> simp

theorem restrict_in {U : Set P} (hu : MeasurableSet U) {p : P} (hp : p ∈ U)
    (Y : Table.Map P) : restrict hu Y p = Y p := by
  rw [restrict,Flow.pullback_apply,Set.indicator_of_mem hp,Pi.one_apply,one_mul]
  rfl

theorem restrict_out {U : Set P} (hu : MeasurableSet U) {p : P} (hp : p ∉ U)
    (Y : Table.Map P) : restrict hu Y p = 0 := by
  rw [restrict,Flow.pullback_apply,Set.indicator_of_notMem hp,zero_mul]

def discountMap (D : Budget P) (hD : ∀ p, 0 ≤ D.cost p) {ε : ℝ} (hε : 0 < ε) :
    Table.Map P →L[ℝ] Table.Map P :=
  Flow.pullback id measurable_id (D.fee ε) (D.measurable_fee ε) zero_le_one fun p => by
    rw [abs_of_pos (D.fee_pos _ _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (hD _)))

theorem Mobile.restore (h : Mobile l w v q D K T) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) {z₀ : Table.Map F.Tone}
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 z₀))
    {U : Set P} (hu : MeasurableSet U) (hv : ∀ p, D.valid p → p ∈ U)
    (hD : ∀ p, 0 ≤ D.cost p) {S : Table.Map F.Tone → Table.Map P}
    (ha : AnalyticAt ℝ S z₀) (he : ∀ᶠ z in 𝓝 z₀, ∀ p ∈ U, K z p = S z p) :
    Mobile l w v q D (fun z p => S z p) T := by
  intro ε hε
  obtain ⟨A,Z,W,hA,hZ,hm,hs,hr⟩ := h hε
  obtain ⟨a,h₀⟩ := ha
  let L := restrict hu
  let J := discountMap D hD hε
  let I := ((ContinuousLinearMap.id ℝ _) - L).comp J
  have hI := Line.linear I (Evaluates.field h₀ hq ho hw.zero)
  have hi (Y : Table.Map P) (p : P) : I Y p = J Y p - L (J Y) p := rfl
  refine ⟨_,_,fun z => J (S z),bounded_add (bounded_linear L hA) hI.bounded,
    Line.local_evaluation ((Line.linear L hZ).add hI) hw hq ho ?_,
    (read_modulo L hw hm).add (Modulo.refl _ _),fun _ _ => rfl,?_⟩
  · filter_upwards [he] with z hz
    refine Table.ext fun p => ?_
    change L (W z) p + I (S z) p = J (S z) p
    rw [hi]
    by_cases hp : p ∈ U
    · rw [show L (W z) p = W z p from restrict_in hu hp _,
        show L (J (S z)) p = J (S z) p from restrict_in hu hp _,sub_self,add_zero,hs,hz p hp]
      rfl
    rw [show L (W z) p = 0 from restrict_out hu hp _,
      show L (J (S z)) p = 0 from restrict_out hu hp _,sub_zero,zero_add]
  intro B
  filter_upwards [hr B] with s h₁ n i hi' x p hp hd
  let Y := (substitute a z₀ (q s)) i (fun _ => x)
  change L (A s i (fun _ => x)) p + I Y p = _
  rw [hi,show L (J Y) p = J Y p from restrict_in hu (hv p hp) _,
    sub_self,add_zero]
  exact (restrict_in hu (hv p hp) _).trans (h₁ n i hi' x p hp hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
