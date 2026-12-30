module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Stage

/-! Identify scalar homogeneous readings and the target on the same
choices of cuts. Their common slot comparison then gives agreement of
the full measured series in table norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Asymptotics Finset Meet Meet.Weight
open Network Real
open scoped Topology

variable {κ : Type} [Fintype κ]
    {a₁ a₂ b₁ b₂ : ℝ} {Δ : ℝ} {c : κ → Eliminate.Label a₁ a₂ →₀ ℝ}
    {d : κ → Eliminate.Label b₁ b₂ →₀ ℝ} {F : Flow.Frame κ} {β : ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {a A : ℕ → ℝ} {y : ℕ → X} {N : ℕ → ℕ}
    {Z z : ℕ → Table.Map F.Tone} {C : ℝ}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

/-- Slot estimates may be made on any fixed type of ordinary words or
matrix entries before joining the finitely many types. -/
def Reports (l : Filter ℕ) (y : ℕ → X) (a : ℕ → ℝ) (F : Flow.Frame κ)
    (Δ β : ℝ) (c : κ → Eliminate.Label a₁ a₂ →₀ ℝ)
    (d : κ → Eliminate.Label b₁ b₂ →₀ ℝ)
    (p : ℕ → ℕ → F.Tone → X → WordJet.Direction) (Z : ℕ → Table.Map F.Tone) : Prop :=
  ∀ B, ∃ K H b : ℝ, 1 ≤ K ∧ 0 ≤ H ∧ 0 < b ∧ ∀ᶠ D in atTop,
    ∃ U : ∀ q : Label F.size a B, Slot q.tone → Graph.Slot,
      let S := fun q : Label F.size a B => assemble Δ c d β q.tone (U q)
      (∀ᶠ q : Label F.size a B in comap Label.time l,
        (program Δ c d q.tone).finish PowerSeries.C (fun j => (U q j).series) =
          p q.time (depth a D q.time) q.tone (y q.time) ∧
        (S q).target = Z q.time q.tone ∧
        ∀ i, ∀ j ∈ (program Δ c d q.tone).factors i, Graph.Charge (U q j) K (Cut.length j)) ∧
      Graph.Transfer (comap (Graph.Place.time (S := S)) (comap Label.time l))
        (fun q => a q.time.time) Graph.Place.value H b D

omit [Fintype κ] in
theorem selected (ha : PositiveScale l a) (hr : Room l a A N) (hC : 1 ≤ C)
    (hv : Layer.Matches l (Layer.chart F) A N (Layer.weigh F β (Arm.layers p)) v C)
    (hg : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), Arm.Graded (p s j t))
    (B : ℕ) :
    ∀ᶠ D in atTop, ∀ k, ∀ᶠ q : Label F.size a B in comap Label.time l,
      term (coordinate (Layer.chart F) a v B D) k (y ∘ Label.time) q =
        (Layer.load F β q.tone)⁻¹ *
          PowerSeries.coeff k (p q.time (depth a D q.time) q.tone (y q.time)) := by
  filter_upwards [Meet.Weight.valid hC ha B] with D hd k
  have h := (hv k).and (hg.and ((hr.graphs B).and (hd.and (hr.interior D))))
  filter_upwards [tendsto_comap.eventually h] with q hq
  obtain ⟨hh,hg',hb,hd',hn⟩ := hq
  have ht : F.size q.tone ≤ A q.time := q.active.trans hb
  have hj := mem_Icc.mpr ⟨hd' _ q.active,hn⟩
  have he := congrArg (fun L : Coeff X ℝ k => L (fun _ => y q.time))
    (hh q.tone ht _ hj)
  refine he.trans ?_
  change (Layer.load F β q.tone)⁻¹ *
      Arm.represent (p q.time (depth a D q.time) q.tone) k (fun _ => y q.time) = _
  rw [(hg' _ ht _ hj).diagonal]

theorem Reports.single (h : Reports l y a F Δ β c d p Z)
    (ha : PositiveScale l a) (hr : Room l a A N) (hC : 1 ≤ C)
    (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    (hcost : 1 ≤ F.cost) (hβ : 0 ≤ β)
    (hv : Layer.Matches l (Layer.chart F) A N (Layer.weigh F β (Arm.layers p)) v C)
    (hg : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), Arm.Graded (p s j t)) :
    Single l y a Z (Layer.chart F) v := by
  obtain ⟨L,hL,hp⟩ := price Δ c d hA hB hcost hβ
  intro B
  obtain ⟨K,H,b,hK,hH,hb,hd⟩ := h B
  refine ⟨(1 + log (3*K)) * (L*B),H,b,hH,hb,?_⟩
  filter_upwards [hd,selected (y := y) ha hr hC hv hg B] with D hu hm
  obtain ⟨U,he,hs⟩ := hu
  let S := fun q : Label F.size a B => assemble Δ c d β q.tone (U q)
  refine ⟨S,?_,?_,?_,hs⟩
  · intro k
    filter_upwards [hm k,he] with q hq ht
    rw [hq,← ht.1]
    exact ((program Δ c d q.tone).homogeneous (U q) _ k).symm
  · filter_upwards [he] with q hq
    exact hq.2.1.symm
  filter_upwards [he,tendsto_comap.eventually ha.large] with q hq h₁
  have h₀ : 0 ≤ window a q.time := zero_le_one.trans h₁
  have hc := hp q.tone (U q) K _ q.active hq.2.2
  have ht := hc.bounded hK (mul_nonneg hL (mul_nonneg (Nat.cast_nonneg _) h₀))
  rw [mul_assoc,mul_assoc]
  exact ht

theorem Reports.agree (h : Reports l y a F Δ β c d p Z)
    (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hr : Room l a A N) (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    {r : ℕ → F.Tone → ℝ} {G : Arm.Rate} {H : ℝ}
    (hβ : 0 < β) (hcost : G.C * (G.T+G.T) ≤ F.cost)
    (hq : G.r ≤ Flow.markPrice F.ratio.val)
    (hs : Arm.Stage l F A N p r G C H)
    (hv : Layer.Matches l (Layer.chart F) A N (Layer.weigh F β (Arm.layers p)) v C)
    (hz : Layer.Records l F β A r z)
    (hZ : Decay l (Layer.chart F) Z) :
    Selection.Path.Move.Agree l a
      (Selection.Path.Move.values (raw (Layer.chart F) z A N v) (fun _ => y)) (fun _ => Z) := by
  have hc := G.factor.trans hcost
  have he := h.single ha hr hs.initial hA hB hc hβ.le hv hs.graded
  have hf := hs.steps hA hB
  have hw := Layer.weigh_crude (Arm.crude hs.coarse) hc hβ.le
  have hP := Layer.price_le (zero_le_one.trans G.factor) hcost G.pos.le hq
  exact he.agree ha hy hr (hv.data hs.initial (add_nonneg hs.expense (abs_nonneg _)) hr
    (hf.sharp hP hβ) hw hz.zero ((hs.terminal hr).terminal hβ.le hP hs.initial hr hv hz)) hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
