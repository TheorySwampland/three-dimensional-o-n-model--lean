module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Accuracy

/-! A common lookback depth permits a fixed alternative reader at
both endpoints. The local comparison is needed only at the entrance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Reference Asymptotics
open Thermal.Exclusion.Wall.Prediction (Pin)
open Meet.Weight (actual)
variable [MeasurableSingletonClass A] {H r₀ : ℝ}
    {U : Reader (A × Tag.Bits)} {b : Spacing → Spacing}

private theorem mass_compare (u : Rule hν hS h hψ freq δ τ g m z t)
    (hH : 0 < H) (hp : Pin H) (hr : 0 ≤ r₀) (hδ : Real.sqrt H*r₀ ≤ δ/2)
    (hτ : τ ≤ δ/2) {a k : ℕ}
    (hs : ∀ i, a ≤ i → i < a+k → accepted ν g m z t L i)
    {Q : Recovery.Letter.Sensor (A × Tag.Bits) 0 (radius m L a)}
    (ha : Tag.Aligned (radius m L a) Q.read) (hq : Repeated (radius m L a) Q.read)
    (hi : square (Tag.ideal ν ψ f R h.continuous e freq (radius m L a)) Q ≤ r₀^2)
    (hy : ∀ N (v : Word (A × Tag.Bits) N), Q.mass ν v =
      entries (initial ν S b U m L a) (box N) v)
    (N : ℕ) (v : Word (A × Tag.Bits) N) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let X := initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L
    |entries (K.push^[k] (X a)) (box N) v -
      entries (K.push^[k] (initial ν S b U m L a)) (box N) v| ≤
        (box N).card * Real.sqrt H * (r₀*(1/2)^k) := by
  intro K X
  let P := fun i => a ≤ i ∧ accepted ν g m z t L i
  have hP (i) (hi : P i) := hi.2
  have hseg (i : ℕ) (hi : a ≤ i) (hi' : i < a+k) : P i := ⟨hi,hs i hi hi'⟩
  have hi' : square (masked hν hS h hψ P freq g m z t L a) Q ≤ r₀^2 := by
    cases a with
    | zero => simpa only [masked,report,Tagged.original hν hS h hψ freq,radius] using hi
    | succ a =>
      simpa only [masked,report,P,Nat.not_succ_le_self,false_and,↓reduceIte,Tagged.original hν hS h hψ freq]
        using hi
  have hbase : run P K X a = X a := by
    cases a with
    | zero => rfl
    | succ a => simp only [run,P,Nat.not_succ_le_self,false_and,↓reduceIte]
  have hh := compare u hH hp hr hδ hτ hP hseg ha hq hi' hy N v
  unfold masked at hh
  rw [report_segment_mass _ _ _ _ _ hseg,hbase] at hh
  exact hh

theorem alternative (u : Rule hν hS h hψ freq δ τ g m z t)
    (hH : 0 < H) (hp : Pin H) (hr : 0 ≤ r₀) (hδ : Real.sqrt H*r₀ ≤ δ/2)
    (hτ : τ ≤ δ/2) {l : Filter ℕ} {w D : ℕ → ℝ} (hw : Meet.PositiveScale l w)
    (hc : Common l w D) (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (hq : ∀ᶠ n in l, ∃ Q : Recovery.Letter.Sensor (A × Tag.Bits) 0 (radius m L n),
      Tag.Aligned (radius m L n) Q.read ∧ Repeated (radius m L n) Q.read ∧
      square (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) Q ≤ r₀^2 ∧
      ∀ N (v : Word (A × Tag.Bits) N), Q.mass ν v =
        entries (initial ν S b U m L n) (box N) v)
    (j N : ℕ) (v : Word (A × Tag.Bits) N) (s : ℕ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let Y := initial ν S b U m L
    (fun n => entries (letters hν S h ψ freq g m z t L (n+j)) (box N) v -
      entries (fresh K Y (actual w D n) (n+j)) (box N) v) =O[l] fun n => w n^s := by
  intro K Y
  let X := initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L
  have h₁ := u.fresh_accuracy hw hc ha j N v s
  suffices (fun n => entries (fresh K X (actual w D n) (n+j)) (box N) v -
      entries (fresh K Y (actual w D n) (n+j)) (box N) v) =O[l] fun n => w n^s by
    exact (h₁.add this).congr_left fun n => sub_add_sub_cancel _ _ _
  refine IsBigO.trans ?_ (hc.error hw (Real.log_pos one_lt_two) s)
  apply IsBigO.of_bound ((box N).card * Real.sqrt H * r₀)
  filter_upwards [segment hw hc ha j,(lag hw hc j).eventually hq] with n hn hinit
  let k := actual w D n
  have hkn : k ≤ n+j := hn.1.trans (Nat.le_add_right _ _)
  obtain ⟨Q,hA,hR,hi,hy⟩ := hinit
  have hb := mass_compare u hH hp hr hδ hτ (U := U) (b := b)
    (L := L) (a := n+j-k) (k := k) (fun i hi hi' => hn.2 i hi (by omega))
    hA hR hi hy N v
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,Real.exp_neg,
    mul_comm (Real.log 2),Real.exp_natCast_mul,Real.exp_log two_pos,← inv_pow,mul_assoc]
  simpa only [fresh,k,K,X,Y,one_div] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
